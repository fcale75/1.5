import ACSP.HurwitzFiniteActions

/-!
# The dual simple module inside projective even functions

Represent a functional by a dot product on full functions.
Undo the change of variables, then symmetrize. The full
functions need no action of the projective group.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

variable [DecidableEq F] (C : CentralQuotient F G)
    (D E : Formulas F k) (c : F) (nc : c ≠ 0) (opp : ∀ a, D.ψ (c^2*a) = E.ψ (-a))

def embedding : Dual k (S F k) →ₗ[k] Y F k :=
  ((rescale c⁻¹).comp (pairMap C.two)).codRestrict _ (by
    intro l
    obtain ⟨u,rfl⟩ := dot_onto l
    rw [LinearMap.comp_apply,pair_dot,rescale_norm]
    have h : symmetrize F k (rescale c⁻¹ u) ∈ S F k := by
      rw [← range_S C.two]
      exact ⟨_,rfl⟩
    exact (even_iff _).mpr h.2)

include nc in
theorem embedding_dot (u : Functions F k) :
    (embedding C c (dot (rescale c u))).val = symmetrize F k u := by
  change rescale c⁻¹ (pairMap C.two (dot (rescale c u))) = _
  rw [pair_dot,← rescale_norm,cancel_scale c nc]

include nc in
theorem embedding_range : (embedding (k := k) C c).range = (includeS F k).range := by
  apply le_antisymm
  · rintro _ ⟨l,rfl⟩
    obtain ⟨u,rfl⟩ := dot_onto l
    rw [in_simple]
    change rescale c⁻¹ (pairMap C.two (dot u)) 0 = 0
    rw [pair_dot,rescale_apply,smul_zero]
    change u 0 + u (-0) = 0
    rw [neg_zero,CharTwo.add_self_eq_zero]
  rintro _ ⟨v,rfl⟩
  have h := (range_S (k := k) C.two).ge v.property
  obtain ⟨u,hu⟩ := h
  exact ⟨dot (rescale c u),Subtype.ext ((embedding_dot C c nc u).trans hu)⟩

include nc opp in
theorem embedding_equivariant :
    Intertwines (simpleAction C E) (evenAction C D) (embedding C c) := by
  intro g l
  obtain ⟨h,rfl⟩ := C.onto g
  obtain ⟨f,rfl⟩ := dot_onto l
  obtain ⟨u,hu⟩ := (D.Ω h).surjective (rescale c⁻¹ f)
  have e : rescale c (D.Ω h u) = f := by
    rw [hu]
    simpa only [inv_inv] using cancel_scale c⁻¹ (inv_ne_zero nc) f
  rw [← e,D.dual E c nc opp C.odd C.π (simpleAction C E) (simple_apply C E)]
  apply Subtype.ext
  rw [even_apply,embedding_dot C c nc,embedding_dot C c nc,D.norm C.odd]

end
end ACSP.Hurwitz.FiniteModel
