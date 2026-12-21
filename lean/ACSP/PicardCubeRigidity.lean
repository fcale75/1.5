import ACSP.PicardUniversalFamily
import ACSP.ConstantOnAxes

/-! # The theorem of the cube from the Picard functor

Regard a line bundle on X³ as a family on X with parameter space X².
Two trivial faces make its classifying morphism constant on both
axes. Rigidity makes it constant, so the bundle comes from the base.
The remaining face recovers that bundle on the base. -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k A B C D E : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    {X Y Y' Z : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 2100000
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

variable (H : Poincare X) (P : PicardSystem X.left A)
    (S : PicardSystem (X ⨯ X).left B) (T : PicardSystem (X ⨯ X ⨯ X).left D)
    [GrpObj X]
local notation "p" => (prod.fst : X ⨯ X ⟶ X)
local notation "q" => (prod.snd : X ⨯ X ⟶ X)

theorem Poincare.zero_parameter :
    ∃ z : pt ⟶ H.parameter,
      (∀ f, Classifies H.bundle P S 0 f → f = toBase X ≫ z) ∧
      Classifies H.bundle S T 0 (toBase (X ⨯ X) ≫ z) := by
  obtain ⟨f,h,unique⟩ := H.universal P S 0
  let z := (1 : pt ⟶ X) ≫ f
  have eq : ∀ {Y : Over (Spec (CommRingCat.of k))}, (1 : Y ⟶ X) ≫ f = toBase Y ≫ z := by
    intro Y
    unfold z
    rw [← Category.assoc,comp_one]
  have base := h.change_base P S (1 : X ⟶ X)
  rw [map_zero,eq] at base
  refine ⟨z,fun g hg => (unique g hg).trans (unique _ base).symm,?_⟩
  simpa only [map_zero,eq] using h.change_base S T (1 : X ⨯ X ⟶ X)

variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

include H P in
theorem Poincare.from_base (d : D)
    (left : T.pullClass S (triple p 1 q).left d = 0)
    (right : T.pullClass S (triple p q 1).left d = 0) :
    ∃ b : B, d = S.pullClass T (prod.snd : X ⨯ X ⨯ X ⟶ X ⨯ X).left b := by
  obtain ⟨z,unique,zero⟩ := H.zero_parameter P S T
  obtain ⟨f,h,_⟩ := H.universal S T d
  have := H.sep
  have := H.lft
  have axis (g : X ⟶ X ⨯ X)
      (triv : T.pullClass S (prod.map (𝟙 X) g).left d = 0) :
      g ≫ f = toBase X ≫ z := by
    have m := h.change_base P S g
    rw [triv] at m
    exact unique _ m
  have eq : f = toBase _ ≫ z := by
    apply Rigidity.constant_on_axes f z
    · apply axis
      have e : prod.map (𝟙 X) (prod.lift (1 : X ⟶ X) (𝟙 X)) = triple p 1 q := by
        apply prod.hom_ext
        · simp [triple]
        apply prod.hom_ext <;> simp [triple,comp_one]
      rwa [e]
    · apply axis
      have e : prod.map (𝟙 X) (prod.lift (𝟙 X) (1 : X ⟶ X)) = triple p q 1 := by
        apply prod.hom_ext
        · simp [triple]
        apply prod.hom_ext <;> simp [triple,comp_one]
      rwa [e]
  rw [eq] at h
  exact h.vertical zero

include H P in
theorem Poincare.faces : faces S T := by
  intro d first left right
  obtain ⟨b,rfl⟩ := H.from_base P S T d left right
  let j := triple (1 : X ⨯ X ⟶ X) p q
  let m := (prod.snd : X ⨯ X ⨯ X ⟶ X ⨯ X)
  have id : j ≫ m = 𝟙 _ := by unfold j m triple; rw [prod.lift_snd,prod.lift_fst_snd]
  rw [← S.pull_comp T S,show j.left ≫ m.left = 𝟙 _ from congrArg Over.Hom.left id,
    S.pull_id] at first
  rw [first,map_zero]

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem
