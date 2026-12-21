import ACSP.OutsideEntries

/-!
# Extending linear formulas to the finite adeles

The extension commutes with forming a tuple that takes one value
away from t and a second value at the places above t.
-/
namespace ACSP.Picard.Sim.Away
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology Matrix Arithmetic
open scoped NumberField.AdeleRing Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "A" => 𝔸ᶠ[F]

open AmbientPlane.LocalActions
variable {J I : Type} [Fintype I] (f : (I → F) →ₗ[F] (J → F))

def extend (x : I → 𝔸ᶠ[F]) (j : J) : 𝔸ᶠ[F] :=
  ∑ i, x i * algebraMap F 𝔸ᶠ[F] (f (Pi.basisFun F I i) j)

theorem extend_ct : Continuous (extend f) :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem extend_diagonal (x : I → F) (j : J) :
    extend f (fun i => algebraMap F 𝔸ᶠ[F] (x i)) j = algebraMap F 𝔸ᶠ[F] (f x j) := by
  have h : ∑ i, x i • Pi.basisFun F I i = x := by
    simpa only [Pi.basisFun_repr] using (Pi.basisFun F I).sum_repr x
  have a := congrArg (fun z => f z j) h
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at a
  rw [← a,map_sum]
  simp only [extend,map_mul]

theorem extend_outside (t : ℕ) (x y : I → F) (j : J) :
    extend f (fun i => awayValue t (x i) (y i)) j = awayValue t (f x j) (f y j) := by
  unfold awayValue
  rw [← extend_diagonal f x,← extend_diagonal f y]
  simp only [extend,add_mul,mul_assoc,Finset.mul_sum,Finset.sum_add_distrib]

end
end ACSP.Picard.Sim.Away
