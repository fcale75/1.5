import ACSP.ProperRigidityOpen
import ACSP.DeckMultiplicationFactor

/-! # Rigidity of morphisms between proper group varieties -/
namespace ACSP.Inversion.ProjectivePair.Cech.Rigidity
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {T Z : Over (Spec (CommRingCat.of k))}
    [GrpObj T] [GrpObj Z] [IsProper T.hom] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral T.left] (f : T ⟶ Z)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "s" => IsLocalRing.closedPoint k
set_option maxHeartbeats 1800000

/- The difference f(xy)/f(y) depends only on x. -/
set_option backward.isDefEq.respectTransparency false in
theorem difference (x y : pt ⟶ T) :
    ((x*y) ≫ f) / (y ≫ f) = (x ≫ f) / ((1 : pt ⟶ T) ≫ f) := by
  have : IsProper (T ⊗ T).hom := by
    change IsProper (Limits.pullback.fst T.hom T.hom ≫ T.hom)
    infer_instance
  let F : T ⊗ T ⟶ Z := ((fst T T * snd T T) ≫ f) / (snd T T ≫ f)
  let i := Z.left.affineCover.idx ((1 : pt ⟶ Z).left s)
  let j := Z.left.affineCover.f i
  have mem : (1 : pt ⟶ Z).left s ∈ Set.range j := Z.left.affineCover.covers _
  have test (a : pt ⟶ T ⊗ T) (ha : a ≫ fst T T = 1) :
      (a ≫ F).left s ∈ Set.range j := by
    have h : a ≫ F = 1 := by
      unfold F
      rw [GrpObj.comp_div,← Category.assoc,comp_mul,ha,_root_.one_mul,
        Category.assoc,div_self']
    rw [h]
    exact mem
  obtain ⟨V,op,nv,good⟩ := neighbourhood (fst T T) F 1 (Set.range j)
    (IsOpenImmersion.isOpen_range j) test
  let D (b : pt ⟶ T) : T ⟶ Z := (rightTranslate b ≫ f) / (toBase T ≫ b ≫ f)
  have eval (a b : pt ⟶ T) :
      a ≫ D b = ((a*b) ≫ f) / (b ≫ f) := by
    have e : a ≫ toBase T = 𝟙 pt := (comp_toBase a).trans (by ext1; rfl)
    unfold D
    rw [GrpObj.comp_div,← Category.assoc,translate_point,← Category.assoc a (toBase T),e,
      Category.id_comp]
  have eq : D y = D 1 := by
    apply dense_points op ⟨_,nv⟩
    intro a ha
    let l : T ⟶ T ⊗ T := lift (toBase T ≫ a) (𝟙 T)
    have sub : Set.range (l ≫ F).left ⊆ Set.range j := by
      rintro _ ⟨z,rfl⟩
      apply good (l.left z)
      change (l ≫ fst T T).left z ∈ V
      rw [show l ≫ fst T T = toBase T ≫ a from lift_fst _ _]
      change a.left (T.hom z) ∈ V
      rwa [Subsingleton.elim (T.hom z) s]
    have e (b : pt ⟶ T) : b ≫ l ≫ F = a ≫ D b := by
      have bt : b ≫ toBase T = 𝟙 pt := (comp_toBase b).trans (by ext1; rfl)
      rw [eval,← Category.assoc]
      unfold F l
      rw [GrpObj.comp_div,← Category.assoc,comp_mul,Category.assoc,Category.assoc b,
        lift_fst,lift_snd,← Category.assoc b (toBase T),bt,Category.id_comp,Category.comp_id,
        ← Category.assoc,Category.assoc b,lift_snd,Category.comp_id]
    rw [← e,← e]
    exact constant_in_affine _ _ _ j sub
  simpa only [eval,_root_.mul_one] using congrArg (fun g => x ≫ g) eq

theorem fibres : translationFibres f := by
  intro x y eq a
  have h := (difference f a x).trans (difference f a y).symm
  rw [eq] at h
  exact div_left_inj.mp h

theorem factor [IsCommMonObj T] [IsFinite f.left] [Etale f.left] [Surjective f.left] :
    ∃ (n : ℕ) (_ : 0 < n) (g : Z ⟶ T), f ≫ g = (𝟙 T)^n :=
  multiplication_factors f (fibres f)

end
end ACSP.Inversion.ProjectivePair.Cech.Rigidity
