import ACSP.HeckeIntersection

/-! # Degree of the Hecke cover

The points over the principal level are indexed by the right translates
a g K with a in K. The stabilizer is K ∩ g K g⁻¹. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {q n : ℕ} {g : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" q => fullLevel t I q
local notation "P" q => LocalLevel.principal t I q

open PullSystem.Descent LocalLevel
local notation "L" q:max g:max => LocalLevel.intersection q g
local notation "dc" q:max g:max => DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) g

theorem intersection_equiv (a b : K q) :
    a⁻¹*b ∈ (L q g).group.subgroupOf (K q) ↔
      (QuotientGroup.mk (a.val*g) : (G) ⧸ (K q)) = QuotientGroup.mk (b.val*g) := by
  change a.val⁻¹ * b.val ∈ (L q g).group ↔ _
  rw [mem_intersection,and_iff_right ((K q).mul_mem ((K q).inv_mem a.property) b.property),
    QuotientGroup.eq,mul_inv_rev]
  simp only [mul_assoc]

theorem intersection_degree (k : Type) [Field k] (q : ℕ) (g : G) :
    Fintype.card ↥(doubleOperator (k := k) q (dc q g)).weights.support =
      (L q g).group.relIndex (K q) := by
  classical
  let J := (L q g).group.subgroupOf (K q)
  let D := (doubleOperator (k := k) q (dc q g)).weights.support
  let u : (K q) → ↥D := fun a => ⟨QuotientGroup.mk (a.val*g),
    (double_support _ _ _).mpr (DoubleCoset.eq.mpr
      ⟨a.val⁻¹,(K q).inv_mem a.property,1,(K q).one_mem,by simp⟩)⟩
  have eq (a b : K q) : a⁻¹*b ∈ J ↔ u a = u b :=
    by rw [Subtype.ext_iff]; exact intersection_equiv (g := g) a b
  let v : (K q) ⧸ J → ↥D := Quotient.lift u (fun a b h =>
    (eq a b).mp (QuotientGroup.leftRel_apply.mp h))
  have bij : Function.Bijective v := by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
      exact fun h => QuotientGroup.eq.mpr ((eq a b).mpr h)
    intro x
    obtain ⟨y,hy⟩ := QuotientGroup.mk_surjective x.val
    have same := (double_support (k := k) q (dc q g) x.val).mp x.property
    rw [← hy] at same
    obtain ⟨a,ha,b,hb,e⟩ := DoubleCoset.eq.mp
      (show DoubleCoset.mk (K q) (K q) g = DoubleCoset.mk (K q) (K q) y from same.symm)
    refine ⟨QuotientGroup.mk (⟨a,ha⟩ : K q),Subtype.ext ?_⟩
    change QuotientGroup.mk (a*g) = x.val
    rw [← hy,e,QuotientGroup.mk_mul_of_mem _ hb]
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.ofBijective v bij)).symm

end
end ACSP.Picard.Sim.Ball
