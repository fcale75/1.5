import ACSP.CoordinatePlace
import ACSP.RestrictedFactor

/-!
# The arithmetic completion of the coordinate subgroup

For the inclusion of a local factor we use the corresponding instance
of strong approximation. The reverse inclusion follows from closedness.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
noncomputable section
variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t n : ℕ} [Fact t.Prime] [Fact n.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : PlaneFactors r d v G T}
    {x : Place B ℚ_[n]} [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {ρ : (B.hermitian d).group →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {b : AuxiliaryFactor (p ρ U) (j ρ U) x}

omit [NumberField F] [TotallyDisconnectedSpace G] [T2Space G] in
theorem coordinate_projection (b : AuxiliaryFactor (p ρ U) (j ρ U) x) :
    ∀ y : adelic ρ (B.stabilizer d), b.proj y.val ∈ x.coordinate d := by
  apply b.toFactor.project_closure ρ (B.stabilizer d) b.emb b.cont (x.coordinate_closed d)
  intro g hg
  change b.proj (p ρ U (j ρ U g)) ∈ x.coordinate d
  rw [b.atRational]
  exact x.rational_coordinate d hg

structure CoordinateData (f : PlaneFactors r d v G T) (b : AuxiliaryFactor (p ρ U) (j ρ U) x)
    (Δ : Subgroup T) where
  inside : (x.coordinate d).map b.incl ≤ adelic ρ (B.stabilizer d)
  line : ∀ δ ∈ Δ, ∃ u : unitary D, ρ (B.axis d 2 u) = f.τ δ
  projection : (F →ₐ[ℚ] ℚ_[t]) → Hermitian.Projection B d ρ
  splitKer : ∀ i, (projection i).π.ker ≤ (f.split i).proj.ker
  divKer : ∀ i, (projection i).π.ker ≤ f.div.proj.ker
  auxKer : ∀ i, (projection i).π.ker ≤ b.part.ker

set_option maxHeartbeats 800000 in
def CoordinateData.input {Δ : Subgroup T} (data : CoordinateData f b Δ) :
    CoordinateInput f b Δ where
  H := subCompletion ρ (B.stabilizer d) U
  C := adelic ρ (B.stabilizer d)
  q := subρ ρ (B.stabilizer d) U
  φ := submap ρ (B.stabilizer d) U cp
  η := (adelic ρ (B.stabilizer d)).subtype
  onto := (subproperties ρ (B.stabilizer d) U cp).1
  ct := submap_continuous ρ (B.stabilizer d) U cp
  square := submap_projection ρ (B.stabilizer d) U cp
  line := data.line
  k := subj ρ (B.stabilizer d) U
  dense := rational_dense _ _
  diagram g := (submap_apply ρ (B.stabilizer d) U cp g).symm
  loc := b.toFactor.restrict (x.coordinateEquiv d) data.inside (coordinate_projection b)
  compat := b.toFactor.restrict_part _ _ _
  emb := b.toFactor.restrict_embedding _ _ _ b.emb (x.coordinate_embedding d)
  image := b.toFactor.restrict_image _ _ _
  projection := data.projection
  splitKer := data.splitKer
  divKer := data.divKer
  auxKer := data.auxKer

end
end ACSP.Arithmetic
