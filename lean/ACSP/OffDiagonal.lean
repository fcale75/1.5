import ACSP.CompactAxis
import ACSP.AxisAtStandard

/-!
# An off-diagonal coefficient forces unbounded conjugates

For j different from l, conjugating by a norm-one quaternion acting
on coordinate l changes the l-coordinate of g(e_j) from c to c u⁻¹.
If c comes from a nonzero rational quaternion it is a unit, even when
the local algebra is split.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
theorem axis_entry {F A I : Type} [Field F] [Ring A] [StarRing A] [Algebra F A]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F A) (d : I → Fˣ)
    {l j : I} (ne : l ≠ j) (g : (B.hermitian d).group) (u w : unitary A) :
    ((B.axis d l u * g * B.axis d l w).val (Pi.basisFun A I j)) l =
      g.val (Pi.basisFun A I j) l * star u.val := by
  have fix : (B.axis d l w).val (Pi.basisFun A I j) = Pi.basisFun A I j := by
    funext i
    rw [axis_apply]
    split
    · subst i
      rw [Pi.basisFun_apply,Pi.single_eq_of_ne ne,zero_mul]
    rfl
  change (B.axis d l u).val (g.val ((B.axis d l w).val (Pi.basisFun A I j))) l = _
  rw [fix,axis_apply,ite_eq_left rfl]

end ACSP.Hermitian.QuaternionModel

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
variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}

namespace LocalAlgebras
variable (J : LocalAlgebras B P) (Q : IsometryFactors B d M) (l : I)

variable (v : HeightOneSpectrum (𝓞 F))
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "e" => Pi.basisFun (B.completed v) I

theorem compact_of_bounded (C : Set (B.completed v)) (cp : IsCompact C)
    (bound : ∀ g, (J.unitaryAt v g).val ∈ C) :
    IsCompact (Set.univ : Set (P.norms.n v).ker) := by
  have c := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (cp.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr (cp.image continuous_star)))
  have cl : IsClosed ((P.norms.n v).ker : Set (L.G v)) :=
    isClosed_eq (P.norms.ct v) continuous_const
  have cp' := cl.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((J.model v).toHomeomorph.isCompact_preimage.mpr c)
  apply cp'.of_isClosed_subset isClosed_univ
  intro g _
  change (J.model v g.val).val ∈ C ∧ (J.model v g.val).inv ∈ star '' C
  rw [← J.unitaryAt_units]
  exact ⟨bound g,_,bound g,rfl⟩

set_option maxHeartbeats 600000 in
theorem conjugate_entry (j : I) (ne : l ≠ j) (g : M.G v) (u : (P.norms.n v).ker) :
    let t := J.coordinateAction Q l v u
    (Q.model v (t * g * t⁻¹)).val (e j) l =
      (Q.model v g).val (e j) l * star (J.unitaryAt v u).val := by
  dsimp only
  rw [map_mul,map_mul,← map_inv (J.coordinateAction Q l v)]
  rw [J.coordinateAction_apply,J.coordinateAction_apply]
  exact axis_entry (B.localModel (σ)) (localDiagonal d (σ)) ne (Q.model v g)
    (J.unitaryAt v u) (J.unitaryAt v u⁻¹)

theorem unbounded_entry (split : LocalGroups.Standard L v (P.norms.n v))
    (j : I) (ne : l ≠ j) (g : (B.hermitian d).group)
    (nz : g.val (Pi.basisFun D I j) l ≠ 0)
    (C : Set (M.G v)) (cp : IsCompact C)
    (bounded : ∀ t ∈ (J.coordinateAction Q l v).range, t * Q.loc v g * t⁻¹ ∈ C) :
    False := by
  let a := g.val (Pi.basisFun D I j) l
  let f := B.toLocal (σ)
  let eval (x : M.G v) := star (f a⁻¹ * (Q.model v x).val (e j) l)
  have ct : Continuous eval := (continuous_const.mul
    ((continuous_apply l).comp ((continuous_apply (e j)).comp (Q.topology v).continuous))).star
  have eq : (Q.model v (Q.loc v g)).val (e j) l = f a := by
    rw [Q.loc_apply,← basis_map (B.toLocal (σ)) j,localGroup,extendGroup_point]
    rfl
  apply split.noncompact_normOne
  apply J.compact_of_bounded v _ (cp.image ct)
  intro u
  refine ⟨_,bounded _ ⟨u,rfl⟩,?_⟩
  unfold eval
  rw [J.conjugate_entry Q l v j ne,eq,← mul_assoc,← map_mul,inv_mul_cancel₀ nz,
    map_one,one_mul,star_star]

end LocalAlgebras
end
end ACSP.Arithmetic
