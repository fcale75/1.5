import ACSP.AdelicSubgroupCoordinates
import ACSP.RankAtTwoPlaces
import ACSP.StabilizerFiniteImages
import ACSP.OddOrbitInvariance

/-! # Centrality for the stabilizer follows from the binary isometry group -/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}

omit [NumberField F] in
theorem binary_coordinates (B : QuaternionModel F D) (d : Fin 3 → Fˣ) :
    ∃ α : (B.hermitian (firstTwo d)).group ≃* B.stabilizer d,
      ∀ g, B.reindex d axes (α g).val = B.block (d ∘ axes) g := by
  let f := (B.reindex d axes).symm.toMonoidHom.comp (B.block (d ∘ axes))
  have step (g) : B.reindex d axes (f g) = B.block (d ∘ axes) g :=
    (B.reindex d axes).apply_symm_apply _
  let j := f.codRestrict (B.stabilizer d) fun g => (B.axis_range d (f g)).mp ⟨g,(step g).symm⟩
  have inj : Function.Injective j := by
    intro g h eq
    apply B.block_injective (d ∘ axes)
    rw [← step,← step,show f g = f h from congrArg Subtype.val eq]
  have onto : Function.Surjective j := by
    intro h
    obtain ⟨g,hg⟩ := (B.axis_range d h.val).mpr h.property
    exact ⟨g,Subtype.ext ((B.reindex d axes).injective ((step g).trans hg))⟩
  exact ⟨MulEquiv.ofBijective j ⟨inj,onto⟩,step⟩

namespace IsometryFactors
variable (T : IsometryFactors B d M) (std : T.standard)
local notation "S" => FiniteIsometries.factors B (firstTwo d)
local notation "s" => FiniteIsometries.standard B (firstTwo d)

set_option maxHeartbeats 950000 in
theorem central_stabilizer (dense : DenseRange ((S).diagonal s))
    (v : HeightOneSpectrum (𝓞 F)) (h : CentralAway ((S).diagonal s) v) :
    CentralInSubgroup (T.diagonal std) (B.stabilizer d) v := by
  obtain ⟨α,eq⟩ := binary_coordinates B d
  let R := T.relabel axes
  let r := T.relabel_standard axes std
  let i := (S).inclusion R (s) r
  refine central_subgroup_coordinates i α ?_ dense v h
  intro x
  rw [← T.relabel_diagonal axes std (α x).val,eq]
  exact ((S).diagonal_block R (s) r x).symm

end IsometryFactors

namespace FiniteIsometries

theorem central_with_pair {I : Type} [Fintype I] [DecidableEq I] {a : I → Fˣ}
    {σ : F →+* ℝ} (norm : B.NormTheorem) {i j : I}
    (neg : σ (a i).val < 0) (pos : 0 < σ (a j).val)
    (central : CentralityWithPair B a σ) (v : HeightOneSpectrum (𝓞 F)) :
    CentralAway (diagonal B a) v := by
  have ne : i ≠ j := by rintro rfl; exact (not_lt_of_ge pos.le) neg
  obtain ⟨x,y,h,_⟩ := hyperbolic a v norm ne
  exact central (real_pair B a σ neg pos) v ⟨x,y,h⟩

theorem binary_centrality [CharZero D] [IsTotallyReal F] {σ : F →+* ℝ}
    (norm : B.NormTheorem) (neg : σ (d 0).val < 0) (pos : 0 < σ (d 1).val)
    (central : CentralityWithPair B (firstTwo d) σ) (v : HeightOneSpectrum (𝓞 F)) :
    CentralInSubgroup (diagonal B d) (B.stabilizer d) v := by
  have n : σ (firstTwo d 0).val < 0 := neg
  have p : 0 < σ (firstTwo d 1).val := pos
  have dense := strong_indefinite (d := firstTwo d) (i := 0) (j := 1) norm n p
  exact (factors B d).central_stabilizer (standard B d) dense.dense v
    (central_with_pair norm (i := 0) (j := 1) n p central v)

end FiniteIsometries
end
end ACSP.Arithmetic
