import ACSP.ParityCentral
import ACSP.ParityLayer
import ACSP.AdelicParts

/-! # Testing the norm-one part of a scalar multiple separately at each place -/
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

open TwoLines FiniteIdeles

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)


theorem sign_part (R : ReductionAtTwo B r) (u : (P.norms.n v).ker) (b : Kᵥˣ)
    (e : u.val = J.scalar v b) : (P.norms.part v).incl u ∈ (R.withSigns J).range := by
  obtain ⟨z,hz⟩ := scalar_single J b
  have eq : J.points.scalar z = ((P.norms.part v).incl u).val :=
    hz.trans (congrArg (L.factor v).incl e.symm)
  have sq : z^2 = 1 := by
    rw [← scalar_square J,eq]
    exact ((P.norms.part v).incl u).property
  refine ⟨(1,⟨z,sq⟩),?_⟩
  change R.incl J 1 * signInclusion J _ = _
  rw [map_one,one_mul]
  exact Subtype.ext eq

theorem reduction_part (R : ReductionAtTwo B r) (u : (P.norms.n r).ker)
    (e : u.val ∈ (R.localInclusion J).range) :
    (P.norms.part r).incl u ∈ (R.withSigns J).range := by
  obtain ⟨g,hg⟩ := e
  refine ⟨(g,1),?_⟩
  change R.incl J g * signInclusion J 1 = _
  rw [map_one,mul_one]
  exact Subtype.ext (congrArg (L.factor r).incl hg)

theorem prescribed_part (m : ℕ) (u : (P.norms.n v).ker) (b : Kᵥˣ)
    (a : L.G v) (ha : a ∈ localLevel J d c m) (eq : u.val = J.scalar v b * a) :
    ∃ g : SL (place J d c odd).P, ∃ z : (place J d c odd).P, ∃ X,
      (P.norms.part v).incl u = (place J d c odd).i g ∧
      g.val = z • Picard.entry ((place J d c odd).depth m *
        (⟨_,(place J d c odd).int⟩ : (place J d c odd).O)) X := by
  let M := secondGL c d J
  let e : GL (Fin 2) Kᵥ ≃ₜ* L.G v := M.chart
  let g : SL Kᵥ := M.special.symm u
  have image : (P.norms.part v).incl u = secondLine c d J g := by
    apply Subtype.ext
    rw [← second_SL]
    exact congrArg (L.factor v).incl (congrArg Subtype.val (M.special.apply_symm_apply u)).symm
  have mem : e (e.symm a) ∈ localLevel J d c m := (e.apply_symm_apply a).symm ▸ ha
  obtain ⟨Y,hY⟩ := (local_mem J d c m (e.symm a)).mp mem
  refine ⟨g,b.val,Y,image,?_⟩
  change (e.symm u.val).val = b.val • Picard.entry
    (power v (2*m+1) * (⟨_,(small v).le⟩ : (Oᵥ).toSubring)) Y
  have sc : (e.symm (J.scalar v b)).val = b.val • (1 : SplitUnitary.Two Kᵥ) :=
    scalar_matrix J d c b
  rw [eq,map_mul,Units.val_mul,sc,Matrix.smul_mul,Matrix.one_mul,hY]

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

