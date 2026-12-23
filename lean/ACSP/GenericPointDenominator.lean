import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps

/-! # A common denominator at the generic point of a component

For an epimorphism A → B with A reduced and nonzero, any finite list in B
can be brought into the image by one nonzero multiplier from A.
Localize at a minimal prime. The base is now a field and the two maps
into the tensor square coincide, so the elements are scalars. -/
namespace ACSP.GenericPoint
open TensorProduct
noncomputable section
set_option maxHeartbeats 1600000

def determined {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∀ {S : Type} [CommRing S] (u v : B →+* S), (∀ a, u (f a) = v (f a)) → u = v

theorem scalar {K L : Type} [Field K] [CommRing L] [Algebra K L]
    (x : L) (h : x ⊗ₜ[K] (1 : L) = (1 : L) ⊗ₜ[K] x) :
    ∃ k, algebraMap K L k = x := by
  nontriviality L
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  have e := congrArg ((TensorProduct.lid K L).toLinearMap.comp (f.rTensor L)) h
  exact ⟨f x,by simpa [hf, Algebra.smul_def] using e⟩

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem image_scalar (h : determined (algebraMap A B))
    (K L : Type) [Field K] [CommRing L] [Algebra A K] [Algebra K L]
    [Algebra B L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L] (b : B) :
    ∃ k, algebraMap K L k = algebraMap B L b := by
  let u := (Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] L).toRingHom
  let v := (Algebra.TensorProduct.includeRight : L →ₐ[K] L ⊗[K] L).toRingHom
  have he : u.comp (algebraMap B L) = v.comp (algebraMap B L) := by
    apply h
    intro a
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply A K L]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul _
  apply scalar
  exact DFunLike.congr_fun he b


theorem clear_one (h : determined (algebraMap A B)) (M : Submonoid A)
    (field : IsField (Localization M)) (b : B) :
    ∃ d : M, ∃ a : A, algebraMap A B d * b = algebraMap A B a := by
  let N := Algebra.algebraMapSubmonoid B M
  let K := Localization M
  let L := Localization N
  let : Field K := field.toField
  obtain ⟨k,hk⟩ := image_scalar h K L b
  obtain ⟨⟨a,d⟩,hd⟩ := IsLocalization.surj M k
  have eq : algebraMap B L (algebraMap A B d * b) = algebraMap B L (algebraMap A B a) := by
    rw [map_mul, ← IsScalarTower.algebraMap_apply A B L, ← IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L, ← hk, ← map_mul,
      mul_comm]
    exact congrArg (algebraMap K L) hd
  obtain ⟨⟨_,c,hc,rfl⟩,he⟩ := (IsLocalization.eq_iff_exists N L).mp eq
  refine ⟨⟨c,hc⟩ * d,c * a,?_⟩
  simpa only [Submonoid.coe_mul,map_mul,mul_assoc] using he

theorem common [Nontrivial A] [IsReduced A] (h : determined (algebraMap A B))
    {I : Type} (s : Finset I) (b : I → B) :
    ∃ d : A, d ≠ 0 ∧ ∀ i ∈ s, ∃ a : A, algebraMap A B d * b i = algebraMap A B a := by
  classical
  obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes (R := A) (I := ⊥) top_ne_bot.symm
  have := hp.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization _ hp _
  have key (t : Finset I) : ∃ d : p.primeCompl, ∀ i ∈ t,
      ∃ a : A, algebraMap A B d * b i = algebraMap A B a := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨d,hd⟩ := ih
      obtain ⟨c,a,ha⟩ := clear_one h p.primeCompl Ring.KrullDimLE.isField_of_isReduced (b i)
      refine ⟨d*c,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨d.val*a,by rw [Submonoid.coe_mul,map_mul,mul_assoc,ha,map_mul]⟩
      obtain ⟨u,hu⟩ := hd j hj
      exact ⟨c.val*u,by rw [mul_comm d c,Submonoid.coe_mul,map_mul,mul_assoc,hu,map_mul]⟩
  obtain ⟨d,hd⟩ := key s
  exact ⟨d,fun e => d.property (show d.val ∈ p by rw [e];exact p.zero_mem),hd⟩

end
end ACSP.GenericPoint
