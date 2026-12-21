import ACSP.DivisionExponent

/-! # Action on the residue group of the local division algebra -/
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

open IsLocalRing
local notation "Oᵣ" => r.adicCompletionIntegers F
namespace DivisionReduction
variable (h : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
local notation "A" => CompletedDivision.Carrier (completion h)
local notation "C" => CompletedDivision.model (completion h)
variable {k : Type} [Field k] (π : order (completion h).Carrier →+* k)
    (ker : ∀ x, π x = 0 ↔ ‖x.val‖ < 1)

private theorem mapped_conjugation {T H F₀ : Type} [NormedDivisionRing T] [StarRing T]
    [Group H] [Field F₀] [Algebra F₀ T] (M : QuaternionModel F₀ T) (e : Tˣ ≃* H)
    (u : Tˣ) (g : unitary T) :
    (e.toMonoidHom.comp Unitary.toUnits) (conjugateAction M u g) =
      e u * (e.toMonoidHom.comp Unitary.toUnits) g * (e u)⁻¹ := by
  have eq : Unitary.toUnits (conjugateAction M u g) = u * Unitary.toUnits g * u⁻¹ :=
    Units.ext rfl
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,eq,map_mul,map_inv]

theorem normalizes_image (u : (A)ˣ) (hu : ‖u.val‖ = 1) :
    (reduction h two π ker).normalizes (units h u) :=
  ⟨conjugateAction C u,mapped_conjugation C (units h) u,conjugate_residue C π u hu⟩

theorem normalizes (b : (Dᵣ)ˣ) (e : ‖FiniteQuaternions.reduced B r b.val‖ = 1) :
    (reduction h two π ker).normalizes b := by
  have hu : ‖((units h).symm b).val‖ = 1 := by rw [norm_eq,e,Real.sqrt_one]
  simpa only [MulEquiv.apply_symm_apply] using normalizes_image h two π ker _ hu

end DivisionReduction

end FiniteIsometries
end
end ACSP.Arithmetic

