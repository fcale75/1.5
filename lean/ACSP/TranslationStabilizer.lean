import ACSP.PicardTranslationKernel

/-! # The full translation stabilizer of a line bundle

The criterion is imposed for all base schemes with any choice of
representatives of the two Picard groups. It does not choose a dual
abelian variety or a universal bundle. -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech ProjectivePair.Cech.PicardSystem
noncomputable section
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y]

def translationKernel (L : X.left.Modules) (φ : X ⟶ Y) : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of k))} {D E : Type} [AddCommGroup D] [AddCommGroup E]
    (U : PicardSystem T.left D) (V : PicardSystem (X ⨯ T).left E) (x : T ⟶ X),
    let p := (prod.fst : X ⨯ T ⟶ X)
    let q := (prod.snd : X ⨯ T ⟶ T)
    x ≫ φ = 1 ↔ ∃ (b : E) (d : D),
      Nonempty ((Scheme.Modules.pullback p.left).obj L ≅ V.rep b) ∧
      Nonempty ((Scheme.Modules.pullback (p * (q ≫ x)).left).obj L ≅
        V.rep (b + U.pullClass V q.left d))

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (H : Poincare X) (P : PicardSystem X.left A) (Q : PicardSystem (X ⨯ X).left B)
    (φ : X ⟶ Y) [IsMonHom φ] (j : Y ⟶ H.parameter) (a : A)
set_option maxHeartbeats 3200000

theorem translationKernel.of_classifies [Mono j.left]
    (h : Classifies H.bundle P Q (translationFamily P Q a) (φ ≫ j)) :
    translationKernel (P.rep a) φ := by
  intro T D E _ _ U V x p q
  rw [kernel_iff_difference H P Q φ j a h U V x]
  constructor
  · rintro ⟨d,e⟩
    refine ⟨P.pullClass V p.left a,d,⟨P.comparison V p.left a⟩,(P.pull_iff V _ _ _).mp ?_⟩
    exact sub_eq_iff_eq_add'.mp e
  rintro ⟨b,d,hb,hd⟩
  have l := (P.pull_iff V _ _ _).mpr hb
  have r := (P.pull_iff V _ _ _).mpr hd
  refine ⟨d,?_⟩
  change P.pullClass V (p * (q ≫ x)).left a - P.pullClass V p.left a = _
  rw [r,l,add_sub_cancel_left]

end
end ACSP.Inversion
