import ACSP.ThetaKernelDoubling

/-! # A uniform power of two kills the kernel over every test algebra -/
namespace ACSP.Inversion
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R D : Type} [Field k] [CharP k 2] [CommRing R] [Algebra k R]
    [CommRing D] [Algebra k D]
namespace FiniteKernel
variable {Y : Type} [AddCommGroup Y] (p : (R →ₐ[k] D) ↪ Y)
    (Δ : R →ₐ[k] (R ⊗[k] R))
    (add : ∀ f g, p ((productMap f g).comp Δ) = p f + p g)


omit [CharP k 2] in
theorem twice_natural (f : R →ₐ[k] D) :
    twice Δ f = f.comp (twice Δ (AlgHom.id k R)) := by
  have eq (z : R ⊗[k] R) :
      productMap f f z = f (productMap (AlgHom.id k R) (AlgHom.id k R) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact (map_mul f x y).symm
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  exact AlgHom.ext fun x => eq (Δ x)

variable [FiniteDimensional k R]
local notation "rad" => Ideal.jacobson (⊥ : Ideal R)

omit [CharP k 2] in
theorem exists_bound (k R : Type) [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R] :
    ∃ c : ℕ, 2 ≤ c ∧ (Ideal.jacobson (⊥ : Ideal R))^(2^c) = ⊥ := by
  have := IsArtinianRing.of_finite k R
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  refine ⟨n+2,by omega,eq_bot_iff.mpr ?_⟩
  exact (Ideal.pow_le_pow_right (le_trans (Nat.le_add_right n 2)
    (Nat.lt_two_pow_self (n := n+2)).le)).trans (le_of_eq hn)

variable [IsAlgClosed k]

omit [CharP k 2] in
theorem same_reduction (only : Subsingleton (R →ₐ[k] k)) (h : R →ₐ[k] R) (x : R) :
    x - h x ∈ rad := by
  apply Ideal.mem_sInf.mpr
  intro I hI
  obtain ⟨a,ha⟩ := maximal_of_point k I hI.2
  rw [← ha,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun (only.elim a (a.comp h)) x

include add in
theorem killed (only : Subsingleton (R →ₐ[k] k)) (c : ℕ) (nil : rad^(2^c) = ⊥)
    (f : R →ₐ[k] D) : (2^c : ℕ) • p f = 0 := by
  let I := Ideal.map f (Ideal.jacobson (⊥ : Ideal R))
  have same (x : R) : f x - twice Δ f x ∈ I := by
    rw [twice_natural,AlgHom.comp_apply,← map_sub]
    exact Ideal.mem_map_of_mem _ (same_reduction only _ _)
  have hn : I^(2^c) = ⊥ := by
    unfold I
    rw [← Ideal.map_pow,nil,Ideal.map_bot]
  have eq := power p Δ add f _ same c hn
  unfold twice at eq
  rw [add,smul_add] at eq
  exact add_left_cancel ((add_zero _).trans eq) |>.symm

end FiniteKernel
end
end ACSP.Inversion
