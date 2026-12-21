import ACSP.ClassicalParameters
import ACSP.FiniteReducedNorm

/-!
# Prescribing two local conditions on a rational quaternion

Keep the quaternion close to the chosen point at r and independently
approach any two by two matrix at the second prime. The multiplicative
valuation used for square classes sends an inverse uniformizer to +1.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

def atMatrix (c : Integral B v) : D →+* Two Kᵥ :=
  c.δ.toRingEquiv.toRingHom.comp (B.toLocal (algebraMap F Kᵥ))

private theorem matrix_continuous {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    {a b : K} (δ : ℍ[K,a,b] ≃ₐ[K] Two K) : Continuous δ :=
  δ.toLinearEquiv.toContinuousLinearEquiv.continuous

set_option maxHeartbeats 750000 in
theorem dense_at_pair (c : Integral B v) (h : r ≠ v) :
    DenseRange (fun x : D => (B.toLocal (algebraMap F Kᵣ) x, atMatrix c x)) := by
  classical
  let S : Set Pl := {r,v}
  let a : S := ⟨r,Or.inl rfl⟩
  let b : S := ⟨v,Or.inr rfl⟩
  have ab : a ≠ b := fun e => h (congrArg Subtype.val e)
  have : Nonempty S := ⟨a⟩
  have : Finite S := (Set.finite_singleton v).insert r
  let f := fun z : (∀ i : S, B.completed i.val) => (z a,c.δ (z b))
  have onto : Function.Surjective f := by
    rintro ⟨x,y⟩
    refine ⟨Function.update (Pi.single a x) b (c.δ.symm y),?_⟩
    unfold f
    rw [Function.update_of_ne ab,Pi.single_eq_same,Function.update_self,AlgEquiv.apply_symm_apply]
  have ct : Continuous f := (continuous_apply a).prodMk
    ((matrix_continuous c.δ).comp (continuous_apply b))
  exact onto.denseRange.comp (B.finitePlaces S).denseRange ct

def parityVal (v : Pl) : (v.adicCompletion F)ˣ →* Multiplicative ℤ where
  toFun x := WithZero.unzero (show Valued.v x.val ≠ 0 from Valued.v.ne_zero_iff.mpr x.ne_zero)
  map_one' := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero,WithZero.coe_one,Units.val_one,map_one]
  map_mul' x y := by
    apply WithZero.coe_injective
    rw [WithZero.coe_unzero,WithZero.coe_mul,WithZero.coe_unzero,WithZero.coe_unzero,
      Units.val_mul,map_mul]

theorem parityVal_one (v : Pl) : ∃ u, (parityVal v u).toAdd = 1 := by
  obtain ⟨u,hu⟩ := LocalGroups.Standard.exists_uniformizer v
  have eq : parityVal v u = Multiplicative.ofAdd (-1 : ℤ) := by
    apply WithZero.coe_injective
    exact (WithZero.coe_unzero _).trans hu
  exact ⟨u⁻¹,by rw [map_inv,eq]; exact neg_neg (1:ℤ)⟩

theorem parityVal_local (v : Pl) (a : Fˣ) :
    parityVal v (FiniteIdeles.localization v a) = v.valuationOfNeZero a := by
  apply WithZero.coe_injective
  rw [HeightOneSpectrum.valuationOfNeZero_eq]
  exact (WithZero.coe_unzero _).trans (HeightOneSpectrum.adicCompletion.valued_coe _ _ _)

end FiniteIsometries
end
end ACSP.Arithmetic

