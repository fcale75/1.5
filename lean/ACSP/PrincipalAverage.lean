import ACSP.PrincipalTwist

/-! # One finite sum giving invariants under principal units -/
namespace ACSP.ClassSet
open Weil
noncomputable section
variable {D V k : Type} [NormedDivisionRing D] [IsUltrametricDist D]
    [Field k] [AddCommGroup V] [Module k V] (π : Dˣ →* V ≃ₗ[k] V)

def PrincipalAverage {n : ℕ} (d : Fin n → Dˣ) : Prop :=
  0 < n ∧ (∀ i, d i ∈ principalUnits D) ∧ ∀ v g, g ∈ principalUnits D →
    π g (∑ i, π (d i) v) = ∑ i, π (d i) v

theorem exists_principal_average [Finite π.range] :
    ∃ (n : ℕ) (d : Fin n → Dˣ), PrincipalAverage π d := by
  let H := principalSubgroup D
  let G := H.map π
  have : Finite G := Finite.of_injective (Subgroup.inclusion
    (show G ≤ π.range from Subgroup.map_le_range π H)) (Subgroup.inclusion_injective _)
  let _ := Fintype.ofFinite G
  let e := (Fintype.equivFin G).symm
  choose a ha he using fun g : G => g.property
  refine ⟨Fintype.card G,fun i => a (e i),Fintype.card_pos,fun i => ha (e i),?_⟩
  intro v g hg
  have eq : ∑ i, π (a (e i)) v = ∑ z : G, z.val v := by
    simp only [he]
    exact Equiv.sum_comp e (fun z => z.val v)
  rw [eq,map_sum]
  let u : G := ⟨π g,⟨g,hg,rfl⟩⟩
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun z : G => z.val v)

variable {π} {W : Submodule k V} {n : ℕ} {d : Fin n → Dˣ}

omit [IsUltrametricDist D] in
theorem PrincipalAverage.fixed (avg : PrincipalAverage π d) [CharZero k]
    (st : Stable π W) (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W)
    {v : V} (hv : v ∈ W) (L : V →ₗ[k] k) (ne : L v ≠ 0)
    (test : ∑ i, L (π (d i) v) = (n:k) * L v) :
    ∀ y ∈ W, ∀ g ∈ principalUnits D, π g y = y := by
  let w := ∑ i, π (d i) v
  have hw : w ∈ W := W.sum_mem fun i _ => st (d i) _ hv
  have nw : w ≠ 0 := by
    intro zero
    rw [← map_sum,show ∑ i, π (d i) v = 0 from zero,map_zero] at test
    exact mul_ne_zero (Nat.cast_ne_zero.mpr avg.1.ne') ne test.symm
  have depth : DivisionDepthZero π W 1 := by
    intro a _ lt
    refine ⟨w,hw,nw,fun g hg => ?_⟩
    simpa only [MonoidHom.one_apply,Units.val_one,one_smul] using avg.2.2 v g (hg.trans lt)
  intro y hy g hg
  simpa using depth.fixed st irr hy hg

end
end ACSP.ClassSet
