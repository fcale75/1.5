import ACSP.JordanAction

/-!
# The root required for a pair of points in the Cayley plane

Only the point in the ambient group is required to be close to the
base point. The quaternion subalgebra may vary arbitrarily.
-/
namespace ACSP.Cayley.Action
open Filter Topology LocalPower
noncomputable section

variable {K E J G : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {D : Action K E J G} {X : J} {S : G}

omit [IsTopologicalGroup G] in
theorem involution {R H : Type} [Ring R] [Algebra K R] [Group H]
    (Q : D.mat.Unitary R H) {a : H} {Y : J}
    (eq : Q.image a = D.incl Y) (sq : D.mat.mul (D.incl Y) (D.incl Y) = D.mat.one) :
    a * a = 1 := by
  apply Q.faithful
  apply Q.injective
  rw [map_mul Q.rep,map_one Q.rep,Q.mul,Q.one,show Q.ι (Q.rep a) = D.incl Y from eq,sq]

variable [CharZero K] [CompleteSpace K] [CompleteSpace E] [FiniteDimensional K E]

theorem uniform_pair {m : ℕ} (hm : 0 < m) (sq : D.jordan.mul X X = D.jordan.one)
    (invS : S * S = 1) (base : D.reflect X = D.operator S) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ {R H : Type} [Ring R] [Algebra K R] [Group H]
      (Q : D.mat.Unitary R H) (φ : H →* G) (s a : H),
      Q.image s = D.incl X → Q.image (a * s) = D.incl (D.act g X) →
      φ s = S → (∀ b, Q.image (b * s * b⁻¹) = D.incl (D.act (φ b) X)) →
      ∃ r : H, r ^ m = a ∧ φ r ∈ U := by
  have xx : D.mat.mul (D.incl X) (D.incl X) = D.mat.one := by rw [← D.square,sq,D.one]
  have atX : D.formula (D.incl X) = D.operator S := by rw [formula,D.left,base]
  have root := D.mat.reflection_root hm xx invS (ι := D.operator) D.topology
    D.continuous_formula.continuousAt atX hU
  have ct : Continuous (fun g => D.act g X) := (continuous_apply X).comp D.topology.continuous
  let z := fun g => D.mat.mul (D.incl (D.act g X)) (D.incl X)
  have cz : Continuous z :=
    (D.mat.mul.continuous.comp (D.incl.continuous.comp ct)).clm_apply continuous_const
  have z1 : z 1 = D.mat.one := by unfold z; rw [map_one]; exact xx
  have near : Tendsto z (𝓝 1) (𝓝 D.mat.one) := z1 ▸ cz.tendsto 1
  filter_upwards [near.eventually root] with g hg
  intro R H _ _ _ Q φ s a hs ha eq compat
  have inv := involution Q hs xx
  have inv' := involution Q ha (image_square sq g)
  have rev : s * a * s = a⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    simpa only [mul_assoc] using inv'
  have az : Q.image a = z g := by
    unfold z
    rw [← ha,← hs,Product.Unitary.image,Product.Unitary.image,Product.Unitary.image,
      ← Q.mul,← map_mul Q.rep,mul_assoc,inv,mul_one]
  apply hg Q φ s a hs inv rev az eq
  intro b
  rw [compat,conjugate base,map_mul,map_mul,map_inv,eq]

end
end ACSP.Cayley.Action
