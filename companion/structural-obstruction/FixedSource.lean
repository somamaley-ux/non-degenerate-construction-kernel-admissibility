/- Four observational profiles of a fixed source. The code is arbitrary. -/
namespace FixedSource
variable {X C Y Z : Type}

def Covers (e : X → C) (P : X → Y) : Prop :=
  ∀ x y, e x = e y → P x = P y

theorem collision {e : X → C} {P : X → Y} {x y : X}
    (h : e x = e y) (d : P x ≠ P y) :
    ¬ ∃ f : C → Y, ∀ z, f (e z) = P z := by
  rintro ⟨f, hf⟩
  apply d
  rw [← hf x, ← hf y, h]

-- M is the entire product of the other profiles, including all tests promised.
theorem drop_iff (M : X → Y) (D : X → Z) :
    (∃ (C : Type) (e : X → C), Covers e M ∧ ¬ Covers e D) ↔
    ∃ x y, M x = M y ∧ D x ≠ D y := by
  constructor
  · rintro ⟨_, e, keep, lose⟩
    apply Classical.byContradiction
    intro noPair
    apply lose
    intro x y he
    exact Classical.byContradiction (fun ne => noPair ⟨x,y,keep x y he,ne⟩)
  · rintro ⟨x,y,h,ne⟩
    exact ⟨Y, M, fun _ _ t => t, fun hd => ne (hd x y h)⟩

-- Membership determines qualification for any witness type.
theorem member_to_exists {V : Type} (J : X → V → Prop) (e : X → C)
    (all : ∀ x y, e x = e y → ∀ a, J x a ↔ J y a) (x y : X)
    (h : e x = e y) : (∃ a, J x a) ↔ ∃ a, J y a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a,(all x y h a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a,(all x y h a).mpr ha⟩

structure Bank where
  bearer : Bool
  occasion : Bool
  mask : Bool × Bool

def R (x : Bank) := x.bearer
def A (x : Bank) := x.mask
def I (x : Bank) := (x.bearer, x.occasion, x.mask)
def J (x : Bank) (a : Bool) : Prop := (if a then x.mask.2 else x.mask.1) = true
def S (x : Bank) : Bool := x.mask.1 || x.mask.2
def keep (x : Bank) := (R x, A x)
def first : Bank := ⟨false,false,(true,false)⟩
def second : Bank := ⟨false,true,(true,false)⟩

theorem occupied : J first false := rfl
theorem nonconstant : S first ≠ S ⟨false,false,(false,false)⟩ := by decide

theorem qualification (x : Bank) : S x = true ↔ ∃ a, J x a := by
  rcases x with ⟨b,o,l,r⟩
  cases l <;> cases r <;> simp [S, J]

theorem standing_from_membership (e : Bank → C) (ha : Covers e A) :
    Covers e S := by
  intro x y h
  exact congrArg (fun m : Bool × Bool => m.1 || m.2) (ha x y h)

theorem history_supplies (e : Bank → C) (hi : Covers e I) :
    Covers e R ∧ Covers e S ∧ Covers e A := by
  have r : Covers e R := fun x y h => congrArg Prod.fst (hi x y h)
  have a : Covers e A :=
    fun x y h => congrArg (fun t : Bool × Bool × (Bool × Bool) => t.2.2) (hi x y h)
  exact ⟨r, standing_from_membership e a, a⟩

theorem lose_only_attribution :
    Covers keep R ∧ Covers keep S ∧ Covers keep A ∧ ¬ Covers keep I := by
  have r : Covers keep R := fun _ _ h => congrArg Prod.fst h
  have a : Covers keep A := fun _ _ h => congrArg Prod.snd h
  refine ⟨r, standing_from_membership keep a, a, ?_⟩
  intro h
  have bad : false = true := congrArg (fun t : Bool × Bool × (Bool × Bool) => t.2.1)
    (h first second rfl)
  cases bad

theorem verdict_does_not_select :
    ∃ x y, S x = true ∧ S y = true ∧ ¬ ∃ a, J x a ∧ J y a := by
  refine ⟨first, ⟨false,false,(false,true)⟩,rfl,rfl,?_⟩
  rintro ⟨a,ha,hb⟩
  cases a
  · cases hb
  · cases ha

-- Positive marginal answers at different slots do not compose.
theorem split_slots :
    (∃ a : Bool, a = false) ∧ (∃ a : Bool, a = true) ∧
    ¬ ∃ a : Bool, a = false ∧ a = true := by
  refine ⟨⟨false,rfl⟩,⟨true,rfl⟩,?_⟩
  rintro ⟨a,h,k⟩
  cases h.symm.trans k

-- Three positive witness sets. Each is the complement of one element.
def accepts (x a : Fin 3) : Prop := a ≠ x
theorem pairwise_meet : ∀ x y : Fin 3, ∃ a, accepts x a ∧ accepts y a := by
  unfold accepts
  decide
theorem no_selector : ¬ ∃ a, ∀ x : Fin 3, accepts x a := by
  rintro ⟨a,h⟩
  exact h a rfl

end FixedSource
