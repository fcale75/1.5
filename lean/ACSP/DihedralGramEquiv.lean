import ACSP.DihedralFrameGram

/-! # Coordinates for a Hermitian form whose Gram matrix is a permutation -/
namespace ACSP.Hermitian.Form.UnitPair
open Module Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {P : H.UnitPair} {z : V} {m : ℕ}
local notation "J" => Fin 3 ⊕ Fin m
variable {I : Type} [Fintype I] [DecidableEq I] (τ : Equiv.Perm I)
    (b : I → V) (gram : ∀ i j, H.h (b i) (b j) = if i = τ j then 1 else 0)

include gram in
theorem gram_read (x : I → D) (j : I) :
    H.h (Fintype.linearCombination D b x) (b j) = x (τ j) := by
  change H.pairing (b j) _ = _
  rw [Fintype.linearCombination_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  change ∑ i, x i * H.h (b i) (b j) = _
  simp [gram,mul_ite]

include gram in
theorem gram_equiv [FiniteDimensional D V] (dim : Fintype.card I = finrank D V) :
    ∃ f : (I → D) ≃ₗ[D] V, (∀ i, f (Pi.basisFun D I i) = b i) ∧
      ∀ x y, H.h (f x) (f y) = ∑ j, x (τ j) * star (y j) := by
  let L := Fintype.linearCombination D b
  have inj : Function.Injective L := by
    intro x y eq
    funext i
    obtain ⟨j,rfl⟩ := τ.surjective i
    exact (gram_read τ b gram x j).symm.trans
      ((congrArg (fun v => H.h v (b j)) eq).trans (gram_read τ b gram y j))
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq L inj (by rw [finrank_pi,dim]),?_,?_⟩
  · intro i
    change Fintype.linearCombination D b _ = _
    simp [Fintype.linearCombination_apply,Pi.basisFun_apply,Pi.single_apply,ite_smul]
  intro x y
  change H.h (Fintype.linearCombination D b x) (Fintype.linearCombination D b y) = _
  rw [Fintype.linearCombination_apply,Fintype.linearCombination_apply,H.gram_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  simp [gram,mul_ite]

end
end ACSP.Hermitian.Form.UnitPair
