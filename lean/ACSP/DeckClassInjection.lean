import ACSP.DeckClassCharacter

/-! # Faithfulness of the character on classes killed by pullback -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap OddCohomology
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k G C : Type} [Field k] [AddCommGroup G] [AddCommGroup C]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    (v : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (P : PicardSystem X.left C) (j : OddIndex)
set_option maxHeartbeats 1800000
local notation "F" => ((𝟙 X)^j.n)
local notation "K" => killedBy G j.n
local notation "p" => X.hom


variable [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

def classCharacter : P.killedClasses j →+ (K →+ Additive kˣ) := by
  refine AddMonoidHom.mk' (fun a => (exists_character v P j a).choose) ?_
  intro a b
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  apply ((exists_character v P j (a+b)).choose_spec x).unique
  exact ⟨DeckValue.fixed v x.property,DeckValue.onLine.tensor
    (identity_rat (X := X)) (Over.w (F)) (P.line a.val) (P.line b.val)
    (P.product _ _) (P.add (times X j) _ _).some
    ((exists_character v P j a).choose_spec x).choose_spec
    ((exists_character v P j b).choose_spec x).choose_spec⟩

theorem classCharacter_value (a : P.killedClasses j) (x : K) :
    DeckValue.atPoint v j (P.rep a.val) x.val (classCharacter v P j a x).toMul :=
  (exists_character v P j a).choose_spec x

theorem classCharacter_injective [IsAlgClosed k] (et : oddEtale X) :
    Function.Injective (classCharacter v P j) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  have : IsMonHom (F) := power_hom _
  have : Etale (F).left := et _ j.odd
  obtain ⟨fin,onto⟩ := multiplication_cover et j
  let T := Translations.of_kernel (F) (pointInclusion (F) v) (pointInclusion_range (F) v)
  apply Subtype.ext
  apply T.trivial_class P (identity_rat (X := X)) (Over.w (F))
  intro g
  have e : v (.ofAdd g.toAdd.val) ≫ (F) = 1 := g.toAdd.property
  rw [comp_pow,Category.comp_id,← map_pow] at e
  have kill : j.n • g.toAdd.val = 0 :=
    Multiplicative.ofAdd.injective (v.injective (e.trans (map_one v).symm))
  have z := classCharacter_value v P j a ⟨_,kill⟩
  rw [h] at z
  exact z.choose_spec

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
