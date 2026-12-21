import ACSP.AffineIsometry
import ACSP.DiagonalGeneration
import ACSP.InvertedQuotients

/-!
# Strong approximation for isotropic quaternionic forms

At each prime the adelic closure contains the individual component
of every rational transvection. They generate the rational group,
whose image at that prime is dense by orthogonal elimination.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
namespace IsometryFactors
variable (T : IsometryFactors B d M) (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "C" => B.localModel (σ)
local notation "H" => completedForm B d v

open Isotropic
variable (std : T.standard) [CharZero D]

omit [CharZero D] in
theorem isolate {x : I → D} (hx : (B.hermitian d).h x x = 0)
    {p : D} (hp : star p = -p) :
    (M.factor v).incl (T.loc v (transvection hx hp)) ∈ adelic (T.diagonal std) ⊤ := by
  have skew (a : F) : star (algebraMap F D a * p) = -(algebraMap F D a * p) := by
    rw [star_mul,hp,B.star_scalar,neg_mul,Algebra.commutes]
  let g (t : F) := transvection hx (skew t)
  have zero : g 0 = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    rw [show g 0 = transvection hx (skew 0) from rfl,act,map_zero,zero_mul,mul_zero,zero_smul,add_zero]
    rfl
  have one : g 1 = transvection hx hp := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    unfold g
    rw [act,act,map_one,one_mul]
  have inv (a) : (g a)⁻¹ = g (-a) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    unfold g
    rw [Isotropic.sum]
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    rw [act,map_neg,neg_mul,neg_add_cancel,mul_zero,zero_smul,add_zero]
    rfl
  rw [← one]
  refine T.affine_single v g ?_ std zero inv
  intro t y i
  rw [zero,one]
  change (transvection hx (skew t)).val y i =
    y i + algebraMap F D t * ((transvection hx hp).val y i - y i)
  rw [act,act,Pi.add_apply,Pi.add_apply,add_sub_cancel_left,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc _ (algebraMap F D t),← Algebra.commutes]
  simp only [mul_assoc]

theorem strong (iso : ∃ x, (B.hermitian d).h x x = 0 ∧ x ≠ 0) :
    StrongApproximation (T.diagonal std) ⊤ (fun _ => ⊤) := by
  let R := adelic (T.diagonal std) ⊤
  have h (w : Pl) : (M.factor w).incl.range ≤ R := by
    let f := (M.factor w).incl.comp (T.loc w)
    have all : Isotropic.All (R.comap f) :=
      fun _ hx _ hp => T.isolate w std hx hp
    have gen := Isotropic.generate iso all
    rintro _ ⟨y,rfl⟩
    have sub : Set.range (fun g : (B.hermitian d).group => T.loc w g) ⊆ (M.factor w).incl ⁻¹' (R : Set M.H) := by
      rintro _ ⟨g,rfl⟩
      exact show g ∈ R.comap f by rw [gen]; trivial
    exact closure_minimal sub ((Subgroup.isClosed_topologicalClosure _).preimage
      (M.inclusion w)) (T.loc_dense w y)
  exact strongApproximation_iff.mpr (fun y _ => factors_dense h y)

end IsometryFactors
end
end ACSP.Arithmetic
