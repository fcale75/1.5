import ACSP.AdelicCocycleSum
import ACSP.DoubleClass

/-! # Splitting a cocycle on a perfect rational group by testing relations -/
namespace ACSP.Kernel
noncomputable section
open Filter Relations CircleExtension
variable {ι R : Type} [Group R] {L : LocalGroups ι}

variable {G : Type} [Group G] [TopologicalSpace G]

def wordLift (b : measurableCocycles G) (ρ : R →* G) :
    FreeGroup R →* @CircleExtension G _ (borel G) b :=
  FreeGroup.lift (fun r => @section₀ G _ (borel G) b (ρ r))

theorem wordLift_base (b : measurableCocycles G) (ρ : R →* G) (w : FreeGroup R) :
    @CircleExtension.base G _ (borel G) b (wordLift b ρ w) = ρ (value R w) := by
  let _ : MeasurableSpace G := borel G
  have eq : proj.comp (wordLift b ρ) = ρ.comp (value R) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,value_on,wordLift,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun eq w

def wordSign (b : measurableCocycles G) (ρ : R →* G) (w : FreeGroup R) : Circle :=
  @CircleExtension.coord G _ (borel G) b (wordLift b ρ w)

theorem wordSign_mul (b : measurableCocycles G) (ρ : R →* G) (u w : FreeGroup R) :
    wordSign b ρ (u*w) = wordSign b ρ u + wordSign b ρ w -
      b.val (ρ (value R u),ρ (value R w)) := by
  let _ : MeasurableSpace G := borel G
  unfold wordSign
  rw [map_mul,coord_mul,wordLift_base,wordLift_base]

theorem wordSign_of (b : measurableCocycles G) (ρ : R →* G) (x : R) :
    wordSign b ρ (FreeGroup.of x) = 0 := by
  unfold wordSign wordLift
  rw [FreeGroup.lift_apply_of]
  rfl

theorem wordSign_one (b : measurableCocycles G) (ρ : R →* G) :
    wordSign b ρ 1 = 0 := by
  unfold wordSign
  rw [map_one]
  rfl

theorem wordSign_inv_of (b : measurableCocycles G) (ρ : R →* G) (x : R) :
    wordSign b ρ (FreeGroup.of x)⁻¹ = b.val ((ρ x)⁻¹,ρ x) := by
  have h := wordSign_mul b ρ (FreeGroup.of x)⁻¹ (FreeGroup.of x)
  rw [inv_mul_cancel,wordSign_one,wordSign_of,add_zero,map_inv,value_on,map_inv] at h
  exact sub_eq_zero.mp h.symm

theorem wordSign_two (b : measurableCocycles G) (ρ : R →* G)
    (two : ∀ x y, b.val (x,y) + b.val (x,y) = 0) (w : FreeGroup R) :
    wordSign b ρ w + wordSign b ρ w = 0 := by
  induction w using FreeGroup.induction_on with
  | one => rw [wordSign_one,zero_add]
  | of x => rw [wordSign_of,zero_add]
  | inv_of x _ => rw [wordSign_inv_of,two]
  | mul x y hx hy =>
    rw [wordSign_mul,sub_add_sub_comm,add_add_add_comm,hx,hy,two,zero_add,sub_zero]

theorem split_on_relations [Group.IsPerfect R] (b : measurableCocycles G) (ρ : R →* G)
    (zero : ∀ w : relations R, wordSign b ρ w.val.val = 0) :
    ∃ t : R → Circle, ∀ x y, t x + t y - t (x*y) = b.val (ρ x,ρ y) := by
  let _ : MeasurableSpace G := borel G
  let f := (wordLift b ρ).comp (derived R).subtype
  have sub : (projection R).ker ≤ f.ker := by
    intro w hw
    apply MonoidHom.mem_ker.mpr
    apply CircleExtension.ext
    · change (wordLift b ρ w.val).base = 1
      rw [wordLift_base,show value R w.val = 1 from hw,map_one]
    exact zero (⟨w,hw⟩ : relations R)
  let σ := (projection R).liftOfSurjective full ⟨f,sub⟩
  have eq (w : derived R) : σ (projection R w) = f w :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,sub⟩ _
  have base (x : R) : (σ x).base = ρ x := by
    obtain ⟨w,rfl⟩ := full x
    rw [eq]
    exact wordLift_base b ρ w.val
  refine ⟨fun x => (σ x).coord,fun x y => ?_⟩
  dsimp only
  rw [map_mul,coord_mul,base,base,sub_sub_cancel]

end
end ACSP.Kernel
