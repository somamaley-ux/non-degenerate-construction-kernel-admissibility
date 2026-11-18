import KernelReference.AuthorizationDerivation
import KernelReference.AuthorizationExample

/-! ## Original trial observations in the typed authorization calculus

The bearer is the trial. Each result retains the trace offered as its evidence.
The two uses ask respectively for a warranted numerical observation and a
warranted threshold verdict. Both linked and replayed claims concern the same
trial and the same threshold use.
-/

namespace AuthorizationWorked

open KernelReview.DerivationAuthorization
open AuthorizationExample

inductive Use where | observation | threshold

def Answer : Use → Type
  | .observation => Trace × Nat
  | .threshold => Trace × Bool

def original (reading : Trial → Nat) (limit : Nat) :
    Trial → (u : Use) → Answer u → Prop
  | trial, .observation, (t, n) => Observes reading t trial n
  | trial, .threshold, (t, v) => Warrants reading trial limit t v

structure Entry where
  trace : Trace
  trial : Trial
  value : Nat

def acquired (reading : Trial → Nat) (t : Trace) : Entry :=
  ⟨t, t.origin, t.payload reading⟩

def datum (reading : Trial → Nat) (e : Entry) : Prop :=
  e.trace.origin = e.trial ∧ e.trace.payload reading = e.value

abbrev Claim := Judgment Entry Trial Use Answer

def obs (e : Entry) : Claim := .target e.trial .observation (e.trace, e.value)

def threshold (limit : Nat) (e : Entry) : Claim :=
  .target e.trial .threshold (e.trace, decide (limit ≤ e.value))

inductive Rule where | observe (e : Entry) | compare (e : Entry)

def calculus (reading : Trial → Nat) (limit : Nat) : Calculus.{0,0,0} Claim where
  Premise := Trace
  Rule := Rule
  axiomStatement := fun t => .data (acquired reading t)
  arity := fun _ => 1
  input := fun r _ => match r with
    | .observe e => .data e
    | .compare e => obs e
  output := fun r => match r with
    | .observe e => obs e
    | .compare e => threshold limit e

/-- The raw leaf records the acquired provenance. The first rule uses the
observation semantics; the second uses this very observation as the witness
for the threshold verdict. Neither rule assumes a valid endpoint. -/
theorem rules_sound (reading : Trial → Nat) (limit : Nat) :
    LocalSoundness (calculus reading limit)
      (Judgment.valid (datum reading) (original reading limit)) := by
  constructor
  · intro t
    exact ⟨rfl, rfl⟩
  · intro r inputs
    cases r with
    | observe e => exact (observes_iff ..).2 (inputs (0 : Fin 1))
    | compare e => exact ⟨e.value, inputs (0 : Fin 1), rfl⟩

abbrev demo := calculus demoReading 10
abbrev licensed := Judgment.valid (datum demoReading) (original demoReading 10)

def linkedEntry := acquired demoReading linkedTrace

def linkedObservation : Derivation demo (obs linkedEntry) :=
  .apply (G := demo) (Rule.observe linkedEntry) (fun _ => .premise (G := demo) linkedTrace)

def linkedThreshold : Derivation demo (threshold 10 linkedEntry) :=
  .apply (G := demo) (Rule.compare linkedEntry) (fun _ => linkedObservation)

/-- Identify the actual boundary in the linked certificate and its downstream
context. The observation is a distinct use from the threshold judgment. -/
theorem linked_observation_boundary :
    linkedObservation.Within linkedThreshold ∧
    Derivation.InputsTargetFree Judgment.isTarget linkedObservation ∧
    ∃ ctx : Context demo (obs linkedEntry) (threshold 10 linkedEntry),
      ctx.fill linkedObservation = linkedThreshold ∧ ctx.ValidOutside licensed ∧
      (licensed (obs linkedEntry) → licensed (threshold 10 linkedEntry)) := by
  have path : linkedObservation.Within linkedThreshold :=
    Derivation.Within.child (G := demo) (r := Rule.compare linkedEntry)
      (ds := fun _ => linkedObservation) (0 : Fin 1) (.root linkedObservation)
  obtain ⟨ctx, fills⟩ := path.puncture
  have outside := ctx.outside_of_local (rules_sound demoReading 10)
  exact ⟨path, (fun _ => id), ctx, fills, outside, ctx.transmit outside⟩

/-- The general certification theorem yields original endpoint incidence in
this calculus. Soundness rules out *every* derivation of the replayed license,
although both logs and the target's numerical result agree. -/
theorem linked_derives_replay_cannot :
    Nonempty (Derivation demo (.target .current .threshold (linkedTrace, true))) ∧
    Warrants demoReading .current 10 linkedTrace true ∧
    ¬ Nonempty (Derivation demo (.target .current .threshold (replayedTrace, true))) := by
  have licensedEndpoint := (Judgment.certified_boundary demo (datum demoReading)
    (original demoReading 10) (rules_sound demoReading 10) linkedThreshold).1
  refine ⟨⟨linkedThreshold⟩, licensedEndpoint, ?_⟩
  rintro ⟨replay⟩
  exact replay_collision.2.2.2 (replay.sound (rules_sound demoReading 10))

end AuthorizationWorked

