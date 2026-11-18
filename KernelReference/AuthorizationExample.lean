import KernelReference.NecessityRealization

/-!
# A trace that warrants an answer about a specified trial

The domain supplies the identified acquisition event and the original reading at
each trial. An acquisition observes its own trial. A relay can carry that
observation forward. A trace that yields the numerically correct answer about a
different trial can still fail the specified evidence requirement.
-/

namespace AuthorizationExample

open AASC.KernelReference.NecessityRealization

inductive Trial where | current | previous
  deriving DecidableEq

/-- Acquisition is an original event; relay retains the event it received. -/
inductive Trace where
  | acquire (trial : Trial)
  | relay (input : Trace)

def Trace.origin : Trace → Trial
  | .acquire trial => trial
  | .relay input => input.origin

def Trace.payload (reading : Trial → Nat) : Trace → Nat
  | .acquire trial => reading trial
  | .relay input => input.payload reading

def Trace.relays : Trace → Nat
  | .acquire _ => 0
  | .relay input => input.relays + 1

/-- The original observation rules, specified independently of the checker. -/
inductive Observes (reading : Trial → Nat) : Trace → Trial → Nat → Prop where
  | acquire (trial) : Observes reading (.acquire trial) trial (reading trial)
  | relay : Observes reading t trial n → Observes reading (.relay t) trial n

theorem observes_iff (reading : Trial → Nat) (t : Trace) (trial : Trial) (n : Nat) :
    Observes reading t trial n ↔ t.origin = trial ∧ t.payload reading = n := by
  induction t with
  | acquire source =>
    constructor
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .acquire source
  | relay input ih =>
    constructor
    · intro h
      cases h with
      | relay prior => exact ih.1 prior
    · intro h
      exact .relay (ih.2 h)

/-- The same trace must ground both the value used and the target occurrence. -/
def Warrants (reading : Trial → Nat) (trial : Trial) (limit : Nat)
    (t : Trace) (verdict : Bool) : Prop :=
  ∃ n, Observes reading t trial n ∧ decide (limit ≤ n) = verdict

/-- Every warranted answer agrees with the original target's threshold result. -/
theorem warranted_answer_correct {reading : Trial → Nat} {trial : Trial}
    {limit : Nat} {t : Trace} {verdict : Bool} (h : Warrants reading trial limit t verdict) :
    decide (limit ≤ reading trial) = verdict := by
  obtain ⟨n, observed, answer⟩ := h
  have original : reading trial = n := by
    clear answer
    induction observed with
    | acquire _ => rfl
    | relay _ ih => exact ih
  simpa [original] using answer

/-- An executable checker uses original provenance as well as the transmitted number. -/
def check (reading : Trial → Nat) (trial : Trial) (limit : Nat) (t : Trace) : Option Bool :=
  if t.origin = trial then some (decide (limit ≤ t.payload reading)) else none

theorem check_sound_complete (reading : Trial → Nat) (trial : Trial) (limit : Nat)
    (t : Trace) (verdict : Bool) :
    check reading trial limit t = some verdict ↔ Warrants reading trial limit t verdict := by
  constructor
  · intro result
    by_cases linked : t.origin = trial
    · refine ⟨t.payload reading, (observes_iff ..).2 ⟨linked, rfl⟩, ?_⟩
      simpa [check, linked] using result
    · simp [check, linked] at result
  · rintro ⟨n, observed, threshold⟩
    obtain ⟨linked, payload⟩ := (observes_iff ..).1 observed
    simp [check, linked, payload, threshold]

/-- The reduced log records the declared target, payload and relay count. -/
def rawLog (reading : Trial → Nat) (target : Trial) (t : Trace) : Trial × Nat × Nat :=
  (target, t.payload reading, t.relays)

def demoReading : Trial → Nat := fun _ => 12

def linkedTrace : Trace := .relay (.acquire .current)
def replayedTrace : Trace := .relay (.acquire .previous)

/-- Same target, log, and objectively true threshold verdict. Only one trace
warrants that verdict under the original observation rules. -/
theorem replay_collision :
    rawLog demoReading .current linkedTrace = rawLog demoReading .current replayedTrace ∧
    decide (10 ≤ demoReading .current) = true ∧
    Warrants demoReading .current 10 linkedTrace true ∧
    ¬ Warrants demoReading .current 10 replayedTrace true := by
  refine ⟨rfl, rfl, (check_sound_complete ..).1 rfl, ?_⟩
  intro h
  have result := (check_sound_complete ..).2 h
  contradiction

/-- The repository's exact-reader obstruction excludes every raw-log reader.
The counterexample concerns warrant for the specified trace use, even though
a constant-positive reader would return the correct threshold truth here. -/
theorem no_exact_raw_log_reader :
    ¬ ∃ reader, Exact id (rawLog demoReading .current)
      (fun trace verdict => Warrants demoReading .current 10 trace verdict) reader := by
  obtain ⟨sameLog, _, linked, replayed⟩ := replay_collision
  exact fibre_collision_excludes_exact_reader _ _ _
    ⟨linkedTrace, replayedTrace, true, sameLog, Or.inl ⟨linked, replayed⟩⟩

end AuthorizationExample

