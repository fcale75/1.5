import ACSP.DihedralCancelSection

/-! # The negative of the origin divisor and its inverse image has no sections -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open SectionDivisor
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) {a : A}
    {s : Γ(P.rep a,⊤)} (cut : CutsOut (L := P.rep a) s (identityPoint E))

include cut in
theorem inverse_cut :
    CutsOut (L := P.rep (P.pullClass P (inverseMap E) a))
      ((alongSection (P.comparison P (inverseMap E) a)).app ⊤ s) (identityPoint E) := by
  intro Z u
  refine (composite_zero (P.comparison P (inverseMap E) a) s u).trans ?_
  rw [cut]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v,?_⟩
    have e := congrArg (fun t : Z ⟶ E.left => t ≫ inverseMap E) h
    simp only [Category.assoc,identityPoint_fixed,inverseMap_twice,Category.comp_id] at e
    exact e
  rintro ⟨v,rfl⟩
  exact ⟨v,by rw [Category.assoc,identityPoint_fixed]⟩

variable [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]

include cut in
theorem negative_line (nd : ¬ IsDominant (identityPoint E))
    (x : Γ(P.rep (0 - a - P.pullClass P (inverseMap E) a),⊤)) : x = 0 := by
  apply cancel_section P (a := P.pullClass P (inverseMap E) a) (inverse_cut P cut) nd _ _ x
  rw [sub_add_cancel]
  intro y _
  apply cancel_section P cut nd _ _ y
  rw [sub_add_cancel]
  exact zero_by_frame (identityPoint_over E) P.unit_section.choose_spec

end
end ACSP.Arithmetic.Dihedral
