import Mathlib.Tactic.Group

/-!
# Passing from level at most four to unit edges

Use the group-valued edge formulation of simple connectivity. A flat
labelling of the unit edges extends uniquely across the other edges.
For our application the coefficient group will be the presented group.
-/
namespace ACSP.Hurwitz.Complex
noncomputable section
variable {V G P : Type} [Group P] [Group G]

def Connected (E : V → V → Prop) : Prop :=
  ∀ S : V → Prop, (∀ p q, E p q → S p → S q) → ∀ p q, S p → S q

structure Flat (E : V → V → Prop) (f : V → V → P) : Prop where
  rev : ∀ p q, E p q → f q p = (f p q)⁻¹
  tri : ∀ p q r, E p q → E q r → E p r → f p q * f q r = f p r

def Trivializes (E : V → V → Prop) (P : Type) [Group P] : Prop :=
  ∀ f : V → V → P, Flat E f → ∃ F : V → P, ∀ p q, E p q → f p q = (F p)⁻¹ * F q

structure Neighbours (E U : V → V → Prop) : Prop where
  symm : ∀ {p q}, U p q → U q p
  incl : ∀ {p q}, U p q → E p q
  common : ∀ p q, E p q → ∃ u, U p u ∧ U q u
  linked : ∀ p q, E p q → ∀ S : V → Prop,
    (∀ u v, U p u → U q u → U p v → U q v → U u v → S u → S v) →
    ∀ u v, U p u → U q u → U p v → U q v → S u → S v
  cone : ∀ p q r, E p q → E q r → E p r →
    ¬ (U p q ∧ U q r) → ¬ (U p q ∧ U p r) → ¬ (U q r ∧ U p r) →
    ∃ v, U p v ∧ U q v ∧ U r v

namespace Neighbours
variable {E U : V → V → Prop} (n : Neighbours E U)
include n

theorem connected (h : Connected E) : Connected U := by
  intro S step
  apply h S
  intro p q pq hp
  obtain ⟨u,pu,qu⟩ := n.common p q pq
  exact step u q (n.symm qu) (step p u pu hp)

variable {f : V → V → P} (hf : Flat U f)
include hf

theorem independent (p q : V) (pq : E p q) (u v : V)
    (pu : U p u) (qu : U q u) (pv : U p v) (qv : U q v) :
    f p u * f u q = f p v * f v q := by
  apply n.linked p q pq (fun z => f p u * f u q = f p z * f z q) _ u v pu qu pv qv rfl
  intro a b pa qa pb qb ab ha
  rw [ha,← hf.tri p a b pa ab pb,mul_assoc,hf.tri a b q ab (n.symm qb) (n.symm qa)]

omit hf in
def extend (f : V → V → P) (p q : V) : P := by
  classical
  exact if h : E p q then
    let v := (n.common p q h).choose
    f p v * f v q
  else 1

theorem via (p q : V) (pq : E p q) (v : V) (pv : U p v) (qv : U q v) :
    n.extend f p q = f p v * f v q := by
  rw [extend,dite_eq_left pq]
  exact n.independent hf p q pq _ v (n.common p q pq).choose_spec.1
    (n.common p q pq).choose_spec.2 pv qv

theorem agrees (p q : V) (pq : U p q) : n.extend f p q = f p q := by
  obtain ⟨v,pv,qv⟩ := n.common p q (n.incl pq)
  rw [n.via hf p q (n.incl pq) v pv qv,hf.tri p v q pv (n.symm qv) pq]

theorem flat (symm : ∀ {p q}, E p q → E q p) : Flat E (n.extend f) := by
  constructor
  · intro p q pq
    obtain ⟨v,pv,qv⟩ := n.common p q pq
    rw [n.via hf p q pq v pv qv,n.via hf q p (symm pq) v qv pv,
      mul_inv_rev,hf.rev p v pv,hf.rev v q (n.symm qv)]
  intro p q r pq qr pr
  by_cases a : U p q ∧ U q r
  · rw [n.agrees hf p q a.1,n.agrees hf q r a.2,n.via hf p r pr q a.1 (n.symm a.2)]
  by_cases b : U p q ∧ U p r
  · rw [n.agrees hf p q b.1,n.agrees hf p r b.2,n.via hf q r qr p (n.symm b.1)
      (n.symm b.2),hf.rev p q b.1,mul_inv_cancel_left]
  by_cases c : U q r ∧ U p r
  · rw [n.agrees hf q r c.1,n.agrees hf p r c.2,n.via hf p q pq r c.2 c.1,
      hf.rev q r c.1,inv_mul_cancel_right]
  obtain ⟨v,pv,qv,rv⟩ := n.cone p q r pq qr pr a b c
  rw [n.via hf p q pq v pv qv,n.via hf q r qr v qv rv,n.via hf p r pr v pv rv,
    hf.rev q v qv]
  group

omit hf in
theorem trivializes (symm : ∀ {p q}, E p q → E q p) (h : Trivializes E P) :
    Trivializes U P := by
  intro g hg
  obtain ⟨F,hF⟩ := h _ (n.flat hg symm)
  exact ⟨F,fun p q pq => (n.agrees hg p q pq).symm.trans (hF p q (n.incl pq))⟩

end Neighbours

end
end ACSP.Hurwitz.Complex
