import ACSP.ParitySplitUnits
import ACSP.FullAtAuxiliary

/-! # Recognizing a genuine splitting at a spherical place -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Sp OddDivision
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
open LocalGroups Hecke HeightOneSpectrum
namespace FiniteIsometries
open SplitReduction
set_option maxHeartbeats 2400000

/-- The permutation matrix is a noncentral involution. A division
algebra has no such unit. -/
theorem spherical_split (J : LocalAlgebras B P)
    (M : Standard L v (P.norms.n v)) : ¬ B.divisionAt v := by
  intro dv
  let : NoZeroDivisors (B.completed v) := dv
  let e := M.chart.trans (J.model v)
  let s := ClassSet.interchange (v.adicCompletion F)
  let t := upperOne (v.adicCompletion F)
  have sq : s*s = 1 := by
    change s*s⁻¹ = 1
    exact mul_inv_cancel s
  have z : (e s).val * (e s).val = 1 := by
    rw [← Units.val_mul,← map_mul,sq,map_one,Units.val_one]
  have comm : s*t = t*s := by
    apply e.injective
    rw [map_mul,map_mul]
    apply Units.ext
    rw [Units.val_mul,Units.val_mul]
    rcases mul_self_eq_one_iff.mp z with h|h <;> simp [h]
  have eq := congrArg (fun g : GL (Fin 2) Kᵥ => g.val 0 0) comm
  simp [s,t,ClassSet.interchange,upperOne,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two] at eq

theorem spherical_maximal (M : Standard L v (P.norms.n v)) (U : OpenSubgroup (L.G v))
    (cp : IsCompact (U : Set (L.G v))) (le : L.K v ≤ U) : U ≤ L.K v := by
  let ρ := M.chart.symm.toMulEquiv.toMonoidHom.comp U.toSubgroup.subtype
  have : CompactSpace U := isCompact_iff_compactSpace.mp cp
  have ct : Continuous ρ := M.chart.symm.continuous.comp continuous_subtype_val
  let O := (v.adicCompletionIntegers F).toSubring
  have unit (x : Kᵥ) : x ∈ O ↔ ‖x‖ ≤ 1 := by
    change x ∈ v.adicCompletionIntegers F ↔ _
    rw [mem_adicCompletionIntegers,← Valued.toNormedField.norm_le_one_iff]
  have big (g) (hg : integralGL O g) : g ∈ ρ.range :=
    ⟨⟨_,le ((M.integral g).mpr hg)⟩,M.chart.symm_apply_apply g⟩
  intro x hx
  have ok := (M.integral _).mpr (maximal_integral O unit ρ ct big ⟨x,hx⟩)
  change M.chart (M.chart.symm x) ∈ L.K v at ok
  rwa [M.chart.apply_symm_apply] at ok

end FiniteIsometries
end
end ACSP.Arithmetic
