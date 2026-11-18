import Mathlib.Logic.Basic

/-! The sharp limit of certification from an erased record.
A raw code stands for all original histories that produce it. A partial
reader may affirm, deny, or withhold a verdict. Semantic soundness constrains
each verdict it does issue. All maximality statements concern realized codes. -/
namespace KernelReference.AuthorizationReduction

universe u v
variable {History : Type u} {Code : Type v}
variable (encode : History → Code) (licensed : History → Prop)

def Answers : Bool → Prop → Prop
  | true, p => p
  | false, p => ¬p

def Forces (c : Code) (b : Bool) : Prop :=
  ∀ h, encode h = c → Answers b (licensed h)

def Sound (read : Code → Option Bool) : Prop :=
  ∀ h b, read (encode h) = some b → Answers b (licensed h)

def Mixed (c : Code) : Prop :=
  ∃ yes no, encode yes = c ∧ encode no = c ∧ licensed yes ∧ ¬licensed no

theorem sound_forces {read : Code → Option Bool}
    (ok : Sound encode licensed read) {c : Code} {b : Bool}
    (verdict : read c = some b) : Forces encode licensed c b := by
  intro h eq
  exact ok h b (eq ▸ verdict)

noncomputable def strongestReader (c : Code) : Option Bool := by
  classical
  exact if Forces encode licensed c true then some true
    else if Forces encode licensed c false then some false else none

theorem strongestReader_sound : Sound encode licensed (strongestReader encode licensed) := by
  intro h b verdict
  classical
  by_cases yes : Forces encode licensed (encode h) true
  · simp [strongestReader, yes] at verdict
    subst b
    exact yes h rfl
  · by_cases no : Forces encode licensed (encode h) false
    · simp [strongestReader, yes, no] at verdict
      subst b
      exact no h rfl
    · simp [strongestReader, yes, no] at verdict

theorem strongestReader_iff {c : Code} (realized : ∃ h, encode h = c) (b : Bool) :
    strongestReader encode licensed c = some b ↔ Forces encode licensed c b := by
  constructor
  · exact sound_forces encode licensed (strongestReader_sound encode licensed)
  · intro force
    classical
    cases b with
    | true => simp [strongestReader, force]
    | false =>
      obtain ⟨h, eq⟩ := realized
      have noYes : ¬ Forces encode licensed c true := fun yes => force h eq (yes h eq)
      simp [strongestReader, noYes, force]

theorem every_sound_decision_retained {read : Code → Option Bool}
    (ok : Sound encode licensed read) {c : Code} (realized : ∃ h, encode h = c)
    {b : Bool} (verdict : read c = some b) :
    strongestReader encode licensed c = some b :=
  (strongestReader_iff encode licensed realized b).2
    (sound_forces encode licensed ok verdict)

theorem mixed_forces_abstention {read : Code → Option Bool}
    (ok : Sound encode licensed read) {c : Code} (mixed : Mixed encode licensed c) :
    read c = none := by
  obtain ⟨yes, no, ey, en, good, bad⟩ := mixed
  cases e : read c with
  | none => rfl
  | some b =>
    have force := sound_forces encode licensed ok e
    cases b with
    | false => exact False.elim (force yes ey good)
    | true => exact False.elim (bad (force no en))

theorem strongestReader_abstains_iff_mixed {c : Code} (realized : ∃ h, encode h = c) :
    strongestReader encode licensed c = none ↔ Mixed encode licensed c := by
  constructor
  · intro silent
    classical
    have impossible (b : Bool) : ¬ Forces encode licensed c b := by
      intro force
      have same := (strongestReader_iff encode licensed realized b).2 force
      rw [silent] at same
      cases same
    have noPositive : ¬ ∀ h, encode h = c → licensed h := impossible true
    have noNegative : ¬ ∀ h, encode h = c → ¬ licensed h := impossible false
    have existsYes : ∃ h, encode h = c ∧ licensed h := by
      apply Classical.byContradiction
      intro missing
      exact noNegative (fun h eq good => missing ⟨h, eq, good⟩)
    have existsNo : ∃ h, encode h = c ∧ ¬ licensed h := by
      apply Classical.byContradiction
      intro missing
      apply noPositive
      intro h eq
      apply Classical.byContradiction
      intro bad
      exact missing ⟨h, eq, bad⟩
    obtain ⟨y, ey, yes⟩ := existsYes
    obtain ⟨n, en, no⟩ := existsNo
    exact ⟨y, n, ey, en, yes, no⟩
  · exact mixed_forces_abstention encode licensed (strongestReader_sound encode licensed)

end KernelReference.AuthorizationReduction

