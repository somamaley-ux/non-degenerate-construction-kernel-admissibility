import RoleTrial

/- Removing certification from the three-trial protocol leaves all other
   finite command words available. Relay counts are unbounded. -/
namespace ReportTest
open KernelRoleTrial

def allowed : Cmd → Prop
  | .certify _ => False
  | _ => True

-- The common background fixes all fields except the live origin.
def reportAt (o : Fin 3) (n : Nat) : State :=
  ⟨false, fun _ => true, o, n, (true,false), (true,false), false, false⟩

-- The induction allows any common state whose threshold bits are all true.
def atOrigin (x : State) (o : Fin 3) : State := {x with origin := o}

theorem all_remaining (w : List Cmd) (ok : ∀ c ∈ w, allowed c)
    (x : State) (pos : ∀ i, x.h i = true) (i j : Fin 3) :
    trace step w (atOrigin x i) = trace step w (atOrigin x j) := by
  induction w generalizing x i j with
  | nil => rfl
  | cons c w ih =>
    have hc := ok c (by simp)
    have hw : ∀ d ∈ w, allowed d := fun d h => ok d (by simp [h])
    have same := ih hw x pos i j
    have relay := ih hw {x with hops := x.hops+1} pos i j
    have gate := ih hw {x with phase := true} pos i j
    cases c with
    | certify k => exact False.elim hc
    | bind b =>
      by_cases e : b = x.bearer <;> simp [trace,step,atOrigin,e] at same ⊢
      all_goals exact same
    | assess k => simp only [trace,step,atOrigin] at same ⊢; rw [same]
    | acquire k => rfl
    | relay => simp only [trace,step,atOrigin] at relay ⊢; rw [relay]
    | report => simp only [trace,step,atOrigin,pos] at same ⊢; rw [same]
    | joint =>
      cases e : together x.a x.b <;> simp [trace,step,atOrigin,e] at same ⊢
      all_goals exact same
    | openGate => simp only [trace,step,atOrigin] at gate ⊢; rw [gate]
    | latch =>
      cases e : x.phase <;> simp [trace,step,atOrigin,e] at same ⊢
      all_goals exact same

theorem incoming_pair (n : Nat) :
    (∀ w : List Cmd, (∀ c ∈ w, allowed c) →
      trace step w (reportAt 0 n) = trace step w (reportAt 2 n)) ∧
    trace step [.certify 2] (reportAt 0 n) = [none] ∧
    trace step [.certify 2] (reportAt 2 n) = [some (.verdict true)] := by
  exact ⟨fun w h => all_remaining w h (reportAt 0 n) (fun _ => rfl) 0 2,rfl,rfl⟩

-- Matching a low reading returns a defined false verdict.
theorem false_is_defined :
    trace step [.certify 2] {reportAt 2 0 with h := fun _ => false}
      = [some (.verdict false)] := rfl

end ReportTest
