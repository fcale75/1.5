import ACSP.UnitaryPlace
import ACSP.SimTower
import ACSP.CoordinateCompletion

/-!
# Completions of the special unitary subgroups

The geometric comparison is stated on discrete subgroups. For each
frame we pass to the arithmetic completion at the ambient level.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    [Group G] [TopologicalSpace G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t n : ℕ} [Fact t.Prime] [Fact n.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : SplitPlaces v G}
    {x : Place B ℚ_[n]} [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {ρ : (B.hermitian d).group →* G} {U : OpenSubgroup G} (cp : IsCompact (U : Set G))
    {b : AuxiliaryFactor (p ρ U) (j ρ U) x}
open Picard Depth

abbrev specialGroup (z : B.PlaneFrame d) :=
  (B.hermitian d).special B.quad.toRingHom z.vectors

omit [TotallyDisconnectedSpace G] [T2Space G] in
theorem unitary_projection (b : AuxiliaryFactor (p ρ U) (j ρ U) x) (z : B.PlaneFrame d) :
    ∀ y : adelic ρ (specialGroup z), b.proj y.val ∈ x.subgroup z := by
  apply b.toFactor.project_closure ρ (specialGroup z) b.emb b.cont (x.subgroup_closed z)
  intro g hg
  change b.proj (p ρ U (j ρ U g)) ∈ x.subgroup z
  rw [b.atRational]
  exact x.in_subgroup z hg

structure UnitaryData (f : SplitPlaces v G) (b : AuxiliaryFactor (p ρ U) (j ρ U) x)
    (ℓ : ℕ) [Fact ℓ.Prime] where
  projection : Hermitian.Projection B d ρ
  splitCt : letI := projection.places.topology; ∀ i, (v i).continuousAtPlace
  auxCt : letI := projection.places.topology; x.continuousAtPlace
  split : ∀ z i, ((v i).subgroup z).map (f.split i).incl ≤ adelic ρ (specialGroup z)
  aux : ∀ z : B.PlaneFrame d, (x.subgroup z).map b.incl ≤ adelic ρ (specialGroup z)
  cohomology : ∀ (z : B.PlaneFrame d) (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* adelic ρ (specialGroup z)),
    f.BasisAt z (adelic ρ (specialGroup z)).subtype σ →
    ∀ a Y, (∀ h, IsUnit (Y h)) →
      Sim.Cohomology (t := t) (q := a) (I := F →ₐ[ℚ] ℚ_[t])
        (Coeff ℓ) (Arithmetic.diagonal ρ (specialGroup z))
        (σ.comp (splitMap (PadicInt.subring t) t (2*a) Y))

set_option maxHeartbeats 1600000 in
def UnitaryData.input {ℓ : ℕ} [Fact ℓ.Prime] (data : UnitaryData f b ℓ) (ne : ℓ ≠ t) :
    UnitaryInput f b ℓ where
  H z := subCompletion ρ (specialGroup z) U
  C z := adelic ρ (specialGroup z)
  q z := subρ ρ (specialGroup z) U
  cp z := subcompact ρ (specialGroup z) U cp
  φ z := submap ρ (specialGroup z) U cp
  η z := (adelic ρ (specialGroup z)).subtype
  onto z := (subproperties ρ (specialGroup z) U cp).1
  op z := (subproperties ρ (specialGroup z) U cp).2.1
  proper z := (subproperties ρ (specialGroup z) U cp).2.2
  ct z := submap_continuous ρ (specialGroup z) U cp
  square z := submap_projection ρ (specialGroup z) U cp
  loc z := b.toFactor.restrict (x.frameEquiv z) (data.aux z) (unitary_projection b z)
  compat z := b.toFactor.restrict_part _ _ _
  projection := data.projection
  splitCt := data.splitCt
  auxCt := data.auxCt
  rational z g h := ⟨_,submap_apply ρ (specialGroup z) U cp ⟨g,h⟩⟩
  emb z := IsEmbedding.subtypeVal
  split z i := by rw [Subgroup.range_subtype]; exact data.split z i
  aux z := b.toFactor.restrict_image _ _ _
  tower z σ base a Y h := by
    exact (data.cohomology z σ base a Y h).tower
      (CharP.cast_ne_zero_of_ne_of_prime (Coeff ℓ) (Fact.out : t.Prime) ne)
      (sublevel_compact ρ (specialGroup z) U cp) (diagonal_dense ρ (specialGroup z))

end
end ACSP.Arithmetic
