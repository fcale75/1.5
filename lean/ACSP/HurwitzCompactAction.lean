import ACSP.HurwitzCompactLevel

/-! # The action on completed characters is conjugation -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace
variable {F : Type} [Field F] [Fintype F] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient F G}

open Levels Kernel CentralRestriction
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    {k : Type} [Field k] [CharP k 2]
    {L : LinearLift R C}

namespace CompactLevel
variable (A : CompactLevel L E)

omit [IsTopologicalGroup E] [CompactSpace E] in
theorem wordsAt_onto : Function.Surjective A.wordsAt := by
  intro w
  obtain ⟨x,hx⟩ := L.bijective.2 w
  have h : A.d x.val ∈ A.U := MonoidHom.mem_ker.mpr ((A.extends_joint _).trans
    (MonoidHom.mem_ker.mp x.property))
  exact ⟨⟨x.val,h⟩,hx⟩

theorem extend_injective : Function.Injective (A.extend (k := k)) := by
  intro f h eq
  apply AddMonoidHom.ext
  intro n
  obtain ⟨x,hx⟩ := A.wordsAt_onto n.toMul
  change f (.ofMul n.toMul) = h (.ofMul n.toMul)
  rw [← hx,← A.eval_extend,← A.eval_extend,eq]

variable [N.Normal]

theorem extend_action (x : Linear) (f : LevelSpace.Space k N) :
    A.extend (LevelSpace.action k N (L.q x) f) = onV E A.U k (A.d x) (A.extend f) := by
  apply discrete_injective A.dense A.open_ker
  apply AddMonoidHom.ext
  intro n
  let y := conjugate (A.U.comap A.d) x⁻¹ n.toMul
  have e : atLevel A.d A.U y = (A.d x)⁻¹ • atLevel A.d A.U n.toMul := by
    apply Subtype.ext
    change A.d (x⁻¹*n.toMul.val*x⁻¹⁻¹) = (A.d x)⁻¹*A.d n.toMul.val*((A.d x)⁻¹)⁻¹
    rw [map_mul,map_mul,map_inv,map_inv,map_inv]
  have b : A.wordsAt y = conjugate N (L.q x)⁻¹ (A.wordsAt n.toMul) := by
    apply Subtype.ext
    change L.q (x⁻¹*n.toMul.val*x⁻¹⁻¹) = (L.q x)⁻¹*L.q n.toMul.val*((L.q x)⁻¹)⁻¹
    rw [map_mul,map_mul,map_inv,map_inv,map_inv]
  change (A.extend _).val (atLevel A.d A.U n.toMul) =
    (A.extend f).val ((A.d x)⁻¹ • atLevel A.d A.U n.toMul)
  rw [A.eval_extend,← e,A.eval_extend,b]
  rfl

theorem extend_full (x : Linear) (f : LevelSpace.Space k N) :
    A.extend (R.full k (cubic (L.q x),C.π (L.r x)) f) =
      onV E A.U k (A.d x) (A.extend f) := by
  rw [← L.comm,R.full_apply,A.extend_action]

end CompactLevel

end
end ACSP.Hurwitz.Arithmetic
