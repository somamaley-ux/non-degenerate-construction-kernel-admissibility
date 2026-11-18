import KernelReference.ObjecthoodNecessity

/-! Typed authorization in finite certificates.

The certificate specifies which judgment each occurrence asserts and exactly
which judgments a rule consumes. Original incidence evidence is obtained by
induction from warranted premises and sound rule instances. A boundary
occurrence lies in this very derivation and has no earlier target anywhere
among its supporting subderivations. Its claim can differ from the endpoint.
-/

namespace KernelReview.DerivationAuthorization

universe u v w

/-- Rules have finitely many typed premise positions, including possibly zero. -/
structure Calculus (Statement : Type u) where
  Premise : Type v
  Rule : Type w
  axiomStatement : Premise → Statement
  arity : Rule → Nat
  input : (r : Rule) → Fin (arity r) → Statement
  output : Rule → Statement

variable {S : Type u} {G : Calculus.{u,v,w} S}

inductive Derivation (G : Calculus.{u,v,w} S) : S → Type (max u v w) where
  | premise (p : G.Premise) : Derivation G (G.axiomStatement p)
  | apply (r : G.Rule) (children : ∀ i, Derivation G (G.input r i)) :
      Derivation G (G.output r)

structure LocalSoundness (G : Calculus S) (valid : S → Prop) : Prop where
  premise : ∀ p, valid (G.axiomStatement p)
  rule : ∀ r, (∀ i, valid (G.input r i)) → valid (G.output r)

namespace Derivation

theorem sound {valid : S → Prop} (L : LocalSoundness G valid) {s : S}
    (d : Derivation G s) : valid s := by
  induction d with
  | premise p => exact L.premise p
  | apply r _ ih => exact L.rule r ih

/-- A selected occurrence sits in an actual premise position of every rule
    traversed on the way to the endpoint. -/
inductive Within : {a b : S} → Derivation G a → Derivation G b → Prop where
  | root (d : Derivation G a) : Within d d
  | child {r : G.Rule} {ds : ∀ i, Derivation G (G.input r i)}
      (i : Fin (G.arity r)) {c : Derivation G a} :
      Within c (ds i) → Within c (.apply r ds)

def TargetFree (target : S → Prop) : {s : S} → Derivation G s → Prop
  | _, .premise p => ¬ target (G.axiomStatement p)
  | _, .apply r ds => ¬ target (G.output r) ∧ ∀ i, TargetFree target (ds i)

/-- This condition reaches arbitrarily far down each input subderivation. -/
def InputsTargetFree (target : S → Prop) : {s : S} → Derivation G s → Prop
  | _, .premise _ => True
  | _, .apply _ ds => ∀ i, TargetFree target (ds i)

theorem free_or_has_boundary (target : S → Prop) {s : S} (d : Derivation G s) :
    TargetFree target d ∨
      ∃ (j : S) (c : Derivation G j), Within c d ∧ target j ∧ InputsTargetFree target c := by
  classical
  induction d with
  | premise p =>
    by_cases h : target (G.axiomStatement p)
    · exact Or.inr ⟨_, .premise p, .root _, h, trivial⟩
    · exact Or.inl h
  | apply r ds ih =>
    by_cases allFree : ∀ i, TargetFree target (ds i)
    · by_cases h : target (G.output r)
      · exact Or.inr ⟨_, .apply r ds, .root _, h, allFree⟩
      · exact Or.inl ⟨h, allFree⟩
    · obtain ⟨i, used⟩ := not_forall.mp allFree
      obtain free | ⟨j, cut, path, authorized, inputs⟩ := ih i
      · exact (used free).elim
      · exact Or.inr ⟨j, cut, .child i path, authorized, inputs⟩

theorem boundary_of_target (target : S → Prop) {s : S} (d : Derivation G s)
    (selected : target s) :
    ∃ (j : S) (c : Derivation G j), Within c d ∧ target j ∧ InputsTargetFree target c := by
  obtain h | boundary := free_or_has_boundary target d
  · cases d with
    | premise p => exact (h selected).elim
    | apply r ds => exact (h.1 selected).elim
  · exact boundary

/-- A syntax with no target premises and no rule introducing a target from
only non-target inputs has no target derivations. For a nullary rule the
input condition is vacuous, so its output must also be non-target. -/
theorem no_target_derivation (target : S → Prop)
    (premises : ∀ p, ¬ target (G.axiomStatement p))
    (rules : ∀ r, (∀ i, ¬ target (G.input r i)) → ¬ target (G.output r))
    {s : S} (h : target s) : ¬ Nonempty (Derivation G s) := by
  rintro ⟨d⟩
  have absent : ¬ target s := d.sound
    (valid := fun j => ¬ target j) ⟨premises, rules⟩
  exact absent h

end Derivation

/-- Puncture one occurrence in a derivation, retaining its precise rule-input
position and all sibling derivations. No subtree at the hole is stored. -/
inductive Context (G : Calculus.{u,v,w} S) (hole : S) : S → Type (max u v w) where
  | empty : Context G hole hole
  | under (r : G.Rule) (i : Fin (G.arity r))
      (siblings : ∀ j, j ≠ i → Derivation G (G.input r j))
      (inner : Context G hole (G.input r i)) : Context G hole (G.output r)

namespace Context

def fill {a b : S} (ctx : Context G a b) (replacement : Derivation G a) :
    Derivation G b :=
  match ctx with
  | .empty => replacement
  | .under r i others inner =>
    .apply r (fun j => if h : j = i then h.symm ▸ inner.fill replacement else others j h)

/-- The rules along the path are sound and all untouched siblings have valid
judgments. In particular, this hypothesis says nothing about the hole. -/
def ValidOutside (valid : S → Prop) {a b : S} (ctx : Context G a b) : Prop :=
  match ctx with
  | .empty => True
  | .under r i _ inner =>
      ((∀ j, valid (G.input r j)) → valid (G.output r)) ∧
      (∀ j, j ≠ i → valid (G.input r j)) ∧ inner.ValidOutside valid

theorem outside_of_local {valid : S → Prop} (L : LocalSoundness G valid)
    {a b : S} (ctx : Context G a b) : ctx.ValidOutside valid := by
  induction ctx with
  | empty => trivial
  | under r i siblings inner ih =>
    exact ⟨L.rule r, fun j h => (siblings j h).sound L, ih⟩

theorem transmit {valid : S → Prop} {a b : S} (ctx : Context G a b)
    (outside : ctx.ValidOutside valid) (hole : valid a) : valid b := by
  induction ctx with
  | empty => exact hole
  | under r i siblings inner ih =>
    obtain ⟨rule, otherValid, innerValid⟩ := outside
    apply rule
    intro j
    by_cases h : j = i
    · subst j
      exact ih innerValid
    · exact otherValid j h

end Context

theorem Derivation.Within.puncture {a b : S} {c : Derivation G a} {d : Derivation G b}
    (p : c.Within d) : ∃ ctx : Context G a b, ctx.fill c = d := by
  induction p with
  | root => exact ⟨.empty, rfl⟩
  | @child r ds i c prev ih =>
    obtain ⟨inner, original⟩ := ih
    refine ⟨.under r i (fun j _ => ds j) inner, ?_⟩
    unfold Context.fill
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simpa using original
    · simp [h]

open AASC.KernelReference.IncidenceNecessity
open AASC.KernelReference.ObjecthoodNecessity

/-- A data judgment may concern the same bearer as a target judgment. Only
    the latter asserts the specified original result at that bearer and use. -/
inductive Judgment (Data E Use : Type*) (Value : Use → Type*) where
  | data (entry : Data)
  | target (bearer : E) (use : Use) (answer : Value use)

namespace Judgment

variable {Data E Use : Type*} {Value : Use → Type*}

def isTarget : Judgment Data E Use Value → Prop
  | .data _ => False
  | .target _ _ _ => True

def valid (D : Data → Prop) (J : Incidence E Use Value) :
    Judgment Data E Use Value → Prop
  | .data entry => D entry
  | .target e q a => J e q a

/-- No endpoint warrant is a hypothesis. The endpoint and boundary answers
    have original incidence and the boundary supports the endpoint through
    this certificate's rules, with all other required premises retained. -/
theorem certified_boundary
    (G : Calculus (Judgment Data E Use Value))
    (D : Data → Prop) (J : Incidence E Use Value)
    (localRules : LocalSoundness G (valid D J))
    {e : E} {q : Use} {a : Value q} (d : Derivation G (.target e q a)) :
    J e q a ∧ ∃ (b : E) (u : Use) (v : Value u) (c : Derivation G (.target b u v))
      (ctx : Context G (.target b u v) (.target e q a)),
      c.Within d ∧ Derivation.InputsTargetFree isTarget c ∧
      ctx.fill c = d ∧ ctx.ValidOutside (valid D J) ∧
      J b u v ∧ (canonicalRegime J).Standing (b, u) ∧ (J b u v → J e q a) := by
  have endpoint : J e q a := d.sound localRules
  obtain ⟨j, c, path, target, free⟩ := d.boundary_of_target isTarget trivial
  cases j with
  | data _ => exact target.elim
  | target b u v =>
    have incident : J b u v := c.sound localRules
    obtain ⟨ctx, fill⟩ := path.puncture
    have outside := ctx.outside_of_local localRules
    exact ⟨endpoint, b, u, v, c, ctx, path, free, fill, outside, incident,
      (canonical_standing_iff_original_qualification J b u).2 ⟨v, incident⟩,
      ctx.transmit outside⟩

end Judgment

end KernelReview.DerivationAuthorization
