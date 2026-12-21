import ACSP.TangentSeparation

/-! # The commutator pairing can be tested on tangent vectors

Only the first argument is restricted to first order. The second
argument is still the universal point of the whole kernel.
-/
namespace ACSP.Inversion
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

namespace Cartier
variable {Δ : R →ₐ[k] R ⊗[k] R} {e : (R ⊗[k] R)ˣ}

theorem convolution_point (only : Subsingleton (R →ₐ[k] k)) (p : R →ₐ[k] k) :
    convolution Δ p.toLinearMap p.toLinearMap = p.toLinearMap := by
  have eq (z : R ⊗[k] R) : p (contract p.toLinearMap z) = productMap p p z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [productMap_apply_tmul]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  ext x
  exact (eq (Δ x)).trans (DFunLike.congr_fun (only.elim ((productMap p p).comp Δ) p) x)

theorem identity_value (only : Subsingleton (R →ₐ[k] k)) (p : R →ₐ[k] k)
    (multi : lift Δ e.val = lift includeLeft e.val * lift includeRight e.val) :
    second p.toLinearMap e.val = 1 := by
  have eq (z : R ⊗[k] R) : second p.toLinearMap z =
      productMap (AlgHom.id k R) ((Algebra.ofId k R).comp p) z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [second_tmul,Algebra.smul_def,mul_comm]
    | add x y hx hy => rw [map_add,hx,hy,map_add]
  have prod := convolution_mul multi p.toLinearMap p.toLinearMap
  rw [convolution_point only p] at prod
  have u : IsUnit (second p.toLinearMap e.val) := by
    rw [eq]
    exact e.isUnit.map _
  exact u.mul_right_cancel (prod.symm.trans (one_mul _).symm)

theorem contract_zero {f : R →ₗ[k] k} {z : R ⊗[k] R}
    (h : ∀ g : R →ₗ[k] k, f (second g z) = 0) : contract f z = 0 := by
  by_contra ne
  obtain ⟨g,hg⟩ := Projective.exists_dual_ne_zero k ne
  exact hg ((transpose f g z).symm.trans (h g))

variable [FiniteDimensional k R] [IsAlgClosed k]

theorem perfect_of_tangent (only : Subsingleton (R →ₐ[k] k)) (p : R →ₐ[k] k)
    (multi : lift Δ e.val = lift includeLeft e.val * lift includeRight e.val)
    (test : ∀ f : R →ₗ[k] k, Tangent p f → contract f e.val = 0 → f = 0) :
    Function.Surjective (fun f : R →ₗ[k] k => contract f e.val) := by
  let I := Ideal.jacobson (⊥ : Ideal R)
  have res (x : R) : p x = 0 ↔ x ∈ I := by
    constructor
    · intro hx
      apply Ideal.mem_sInf.mpr
      intro J hJ
      obtain ⟨q,hq⟩ := maximal_of_point k J hJ.2
      rw [← hq,only.elim q p,hx]
    intro hx
    have hm := RingHom.ker_isMaximal_of_surjective p.toRingHom
      (show Function.Surjective p from fun a => ⟨algebraMap k R a,p.commutes a⟩)
    exact Ideal.mem_sInf.mp hx (I := RingHom.ker p.toRingHom) ⟨bot_le,hm⟩
  let S := LinearMap.range (transposeMap e.val)
  have unit : (1:R) ∈ S := ⟨p.toLinearMap,identity_value only p multi⟩
  have mul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S := by
    rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
    exact ⟨_,convolution_mul multi f g⟩
  have sep (f : R →ₗ[k] k) (t : Tangent p f) (z : ∀ x ∈ S, f x = 0) : f = 0 :=
    test f t (contract_zero (fun g => z _ ⟨g,rfl⟩))
  obtain ⟨n,_,nil⟩ := FiniteKernel.exists_bound k R
  let z := (TensorProduct.comm k R R) e.val
  have eq (g : R →ₗ[k] k) : transposeMap z g = contract g e.val := by
    change contract g ((TensorProduct.comm k R R) ((TensorProduct.comm k R R) e.val)) = _
    simp
  suffices h : Function.Surjective (transposeMap z) by
    exact fun x => (h x).imp fun g hg => (eq g).symm.trans hg
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := R))).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  rw [eq] at hf
  apply tangent_separates p I res S unit mul sep (2^n) f
  · rintro _ ⟨g,rfl⟩
    exact (transpose f g e.val).trans (by rw [hf,map_zero])
  intro x _ y hy
  have h : y ∈ I^(2^n) := Ideal.pow_le_pow_right (Nat.le_succ _) hy
  change y ∈ (Ideal.jacobson (⊥ : Ideal R))^(2^n) at h
  rw [nil,Ideal.mem_bot] at h
  rw [h,mul_zero,map_zero]

end Cartier

namespace ThetaBaseChange
variable {T K U L V M : Type}
    [Group T] [Group K] [Group U] [Group L] [Group V] [Group M]
    {E : ThetaExtension R T K} {F : ThetaExtension (R ⊗[k] R) U L}
    {G : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}
    (H : ThetaBaseChange E F G)

/-- Test the derivative in the first variable against the universal
point in the second. This only involves one lift. -/
def TangentTest : Prop :=
  ∃ (p : R →ₐ[k] k) (x : T) (hx : E.q x = H.universal),
    ∀ f : R →ₗ[k] k, (∀ a b, f (a*b) = p a * f b + p b * f a) →
      contract f (H.point x hx).pairing.val = 0 → f = 0

theorem perfect_of_tangent [FiniteDimensional k R] [IsAlgClosed k]
    (only : Subsingleton (R →ₐ[k] k)) (test : H.TangentTest) : H.Perfect := by
  obtain ⟨p,x,hx,h⟩ := test
  intro y hy
  rw [H.independent hy hx]
  exact Cartier.perfect_of_tangent only p (H.triple x hx).bilinear
    (fun f t => h f t.leibniz)

end ThetaBaseChange
end
end ACSP.Inversion
