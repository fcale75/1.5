import ACSP.OriginSectionExtension
import ACSP.UniversalTranslationTest
import ACSP.LineHomEvaluation

/-! # No infinitesimal translations preserve the origin bundle -/
namespace ACSP.OriginDivisor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech LocalFrameMap
open TwoLines.FiniteKernel
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

open MonObj MonoidalCategory CartesianMonoidalCategory Polarization SectionDivisor
variable {C : Over (Spec (CommRingCat.of k))} [GrpObj C] {A : Type} [AddCommGroup A]
  (R : PicardSystem C.left A) (u : A)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem origin_factor {Y : Over (Spec (CommRingCat.of k))} (t : Y ⟶ C) :
    (∃ b, b ≫ identityPoint C = t.left) ↔ t = 1 := by
  have h : Y.hom ≫ identityPoint C = (1 : Y ⟶ C).left :=
    congrArg Over.Hom.left (comp_one (toBase Y) : toBase Y ≫ (1 : pt ⟶ C) = 1)
  constructor
  · rintro ⟨b,e⟩
    have eq : b = Y.hom := by rw [← Over.w t,← e,Category.assoc,identityPoint_over,Category.comp_id]
    subst b
    ext1
    exact e.symm.trans h
  · rintro rfl
    exact ⟨Y.hom,h⟩

theorem no_twist {T : Over (Spec (CommRingCat.of k))} [Subsingleton T.left]
    (x : T ⟶ C) (hx : stabilizes R u x) (p : C ⊗ T ⟶ C) (q : C ⊗ T ⟶ T) :
    Nonempty ((Scheme.Modules.pullback ((q ≫ x) * p).left).obj (R.rep u) ≅
      (Scheme.Modules.pullback p.left).obj (R.rep u)) := by
  obtain ⟨G,g,⟨V⟩⟩ := LineHom.picardGroupFunctor.classes (C ⊗ T).left
  obtain ⟨D,d,⟨Q⟩⟩ := LineHom.picardGroupFunctor.classes T.left
  have z (y : T ⟶ C) : R.pullClass V (q ≫ y).left u = 0 := by
    rw [Over.comp_left,R.pull_comp Q V]
    have eq : R.pullClass Q y.left u = 0 := by
      by_cases ne : Nonempty T.left
      · exact R.pull_constant Q y.left (y.left ne.some) (fun t => congrArg y.left (Subsingleton.elim _ _)) u
      · exact R.pull_constant Q y.left (origin (identityPoint C)) (fun t => (ne ⟨t⟩).elim) u
    rw [eq,map_zero]
  have h := hx _ V q p 1
  have zz := z 1
  rw [comp_one] at zz
  rw [_root_.mul_one,z,zz,sub_self,sub_eq_zero] at h
  exact ⟨R.comparison V _ u ≪≫ eqToIso (congrArg V.rep h) ≪≫ (R.comparison V p.left u).symm⟩

variable [IsAlgClosed k] [IsProper C.hom] [AlgebraicGeometry.IsIntegral C.left]

theorem finite_test [FiniteDimensional k B] [Subsingleton (base k B).left]
    (a : B →ₐ[k] k) (h : onlySection (R.rep u) (identityPoint C))
    (x : base k B ⟶ C) (hx : stabilizes R u x) : x = 1 := by
  let T := base k B
  let p := fst C T
  let q := snd C T
  let t : T ⟶ C ⊗ T := lift 1 (𝟙 T)
  have e : t ≫ p = 1 := lift_fst _ _
  have d : t ≫ q = 𝟙 T := lift_snd _ _
  obtain ⟨i⟩ := no_twist R u x hx p q
  have hh := h
  obtain ⟨s,cut,_⟩ := hh
  have van := vanishes_over_origin (R.line u) a h t.left
    ((origin_factor (t ≫ p)).mpr e) ((alongSection i).app ⊤ s)
  have z := (composite_zero i s t.left).mp van
  rw [← Over.comp_left,comp_mul,← Category.assoc,d,e,Category.id_comp,_root_.mul_one] at z
  exact (origin_factor x).mp ((cut _ _).mp z)

end
end ACSP.OriginDivisor
