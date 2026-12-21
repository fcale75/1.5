import ACSP.LastCoordinate
import ACSP.RationalHyperbolic

/-! # Strong approximation for the stabilizer of the third vector -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open RestrictedProduct
noncomputable section

theorem strong_on_image {ι G R : Type} [Group G] [Group R] {M N : LocalGroups ι}
    (i : LocalGroups.Inclusion M N) {f : R →* M.H} (dense : DenseRange f)
    {ρ : G →* N.H} {S : Subgroup G} {T : ∀ v, Subgroup (N.G v)}
    (rational : ∀ g, i.hom (f g) ∈ S.map ρ) (image : ∀ v, T v ≤ (i.b v).range) :
    StrongApproximation ρ S T := by
  apply strongApproximation_iff.mpr
  intro y hy
  choose x hx using fun v => image v (hy v)
  have int : ∀ᶠ v in cofinite, x v ∈ M.K v := by
    filter_upwards [i.standard,y.eventually] with v hv yv
    exact (hv _).mpr ((hx v).symm ▸ yv)
  let a : M.H := RestrictedProduct.mk x int
  have e : i.hom a = y := by apply RestrictedProduct.ext; exact hx
  rw [← e]
  exact dense.induction_on a ((Subgroup.isClosed_topologicalClosure _).preimage i.continuous)
    (fun g => (S.map ρ).le_topologicalClosure (rational g))

attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
namespace IsometryFactors
variable (T : IsometryFactors B d M) (std : T.standard)
local notation "S" => FiniteIsometries.factors B (firstTwo d)
local notation "s" => FiniteIsometries.standard B (firstTwo d)

omit [CharZero D] in
set_option maxHeartbeats 750000 in
theorem strong_stabilizer_of_dense
    (dense : DenseRange ((S).diagonal s)) :
    StrongApproximation (T.diagonal std) (B.stabilizer d) ((T.actions std).lastStabilizer) := by
  let R := T.relabel axes
  let r := T.relabel_standard axes std
  let i := (S).inclusion R (s) r
  refine strong_on_image i dense ?_ ?_
  · intro g
    let h := (B.reindex d axes).symm (B.block (d ∘ axes) g)
    have e : B.reindex d axes h = B.block (d ∘ axes) g := (B.reindex d axes).apply_symm_apply _
    refine ⟨h,(B.axis_range d h).mp ⟨g,e.symm⟩,?_⟩
    rw [← T.relabel_diagonal axes std h,e]
    exact ((S).diagonal_block R (s) r g).symm
  intro v a ha
  let σ := algebraMap F (v.adicCompletion F)
  have hg : (T.model v a).val (Pi.basisFun (B.completed v) (Fin 3) 2) =
      Pi.basisFun (B.completed v) (Fin 3) 2 := ha
  obtain ⟨k,hk⟩ := ((B.localModel σ).axis_range (localDiagonal d σ) (T.model v a)).mpr hg
  refine ⟨((S).model v).symm k,(R.model v).injective ?_⟩
  change R.model v ((S).block R v (((S).model v).symm k)) = R.model v a
  rw [block_apply]
  exact (congrArg ((B.localModel σ).block (localDiagonal d σ ∘ axes))
    (((S).model v).apply_symm_apply k)).trans hk

theorem strong_stabilizer
    (iso : ∃ x, (B.hermitian (firstTwo d)).h x x = 0 ∧ x ≠ 0) :
    StrongApproximation (T.diagonal std) (B.stabilizer d) ((T.actions std).lastStabilizer) :=
  T.strong_stabilizer_of_dense std ((S).strong (s) iso).dense

end IsometryFactors
end
end ACSP.Arithmetic
