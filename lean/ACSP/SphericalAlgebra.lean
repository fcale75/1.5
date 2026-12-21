import ACSP.SphericalNotDivision

/-! # An integral algebra splitting at any spherical place -/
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

variable {K : Type} [Field K]

def matrixChange (b : GL (Fin 2) K) : Two K ≃ₐ[K] Two K where
  toFun x := b.val * x * (b⁻¹).val
  invFun x := (b⁻¹).val * x * b.val
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_mul' x y := by simp [← mul_assoc]
  map_add' x y := by simp [mul_add,add_mul]
  commutes' a := by rw [← Algebra.commutes a b.val,mul_assoc,Units.mul_inv,mul_one]

theorem matrixChange_adj (b : GL (Fin 2) K) (x : Two K) :
    matrixChange b x.adjugate = (matrixChange b x).adjugate := by
  have form (a : Two K) : a.adjugate = a.trace • (1 : Two K) - a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,trace_fin_two,one_apply]
  rw [form,form (matrixChange b x),map_sub,map_smul,map_one,
    show (matrixChange b x).trace = x.trace from trace_units_conj b x]

variable (J : LocalAlgebras B P)

theorem integral_splitting (M : Standard L v (P.norms.n v)) :
    ∃ δ : B.completed v ≃ₐ[v.adicCompletion F] Two (v.adicCompletion F),
      (∀ x, δ (star x) = adjugate (δ x)) ∧
      ∀ g, g ∈ L.K v ↔ integralGL (v.adicCompletionIntegers F).toSubring (chart J δ g) := by
  obtain ⟨s,adj⟩ := splitting (spherical_split J M)
  let H := (L.K v).toSubgroup
  let : CompactSpace H := L.compact v
  let ρ := (chart J s).toMulEquiv.toMonoidHom.comp H.subtype
  have ct : Continuous ρ := (chart J s).continuous.comp continuous_subtype_val
  obtain ⟨b,hb⟩ := bounded_conjugate ρ fun i j =>
    (Units.continuous_val.comp ct).matrix_elem i j
  let δ := s.trans (matrixChange b⁻¹)
  refine ⟨δ,fun x => ?_,?_⟩
  · rw [AlgEquiv.trans_apply,adj,matrixChange_adj]
    rfl
  let O := (v.adicCompletionIntegers F).toSubring
  have unit (x : Kᵥ) : x ∈ O ↔ ‖x‖ ≤ 1 := by
    change x ∈ v.adicCompletionIntegers F ↔ _
    rw [mem_adicCompletionIntegers,← Valued.toNormedField.norm_le_one_iff]
  have inc (g : L.G v) (hg : g ∈ L.K v) : integralGL O (chart J δ g) := by
    let x : H := ⟨g,hg⟩
    have eq : chart J δ g = b⁻¹ * ρ x * b := by
      apply Units.ext
      change (b⁻¹).val * s (J.model v g).val * ((b⁻¹)⁻¹).val = _
      rw [inv_inv]
      rfl
    rw [eq]
    refine ⟨fun i j => (unit _).mpr (hb x i j),?_⟩
    rw [Units.inv_eq_val_inv,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,← map_inv]
    exact fun i j => (unit _).mpr (hb x⁻¹ i j)
  have op : IsOpen (O : Set Kᵥ) := Valued.isOpen_integer _
  have : CompactSpace O := FiniteIdeles.local_compact v
  let U := OpenSubgroup.comap (chart J δ).toMulEquiv.toMonoidHom
    (chart J δ).continuous (fullGL op)
  have cp : IsCompact (U : Set (L.G v)) :=
    (chart J δ).toHomeomorph.isCompact_preimage.mpr (fullGL.compact op)
  have le : L.K v ≤ U := fun g hg => (fullGL.mem op _).mpr (inc g hg)
  exact fun g => ⟨inc g,fun h => spherical_maximal M U cp le ((fullGL.mem op _).mpr h)⟩

end FiniteIsometries
end
end ACSP.Arithmetic
