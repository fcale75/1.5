import ACSP.RealTraceMatrix
import ACSP.QuadraticApproximation

/-! # A single positive binary plane representing two given lengths

Choose t near √(a+b) simultaneously at every real embedding. Write
a-b as a difference of squares x²-y² with x+y=t. The common remainder
c = a-x² = b-y² is then totally positive. This produces the plane
⟨1,c⟩ and both vectors in it without a local norm principle. -/
namespace ACSP.QuadraticForms
open NumberField Module Inversion.Index Matrix
noncomputable section
variable {F I : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I]

theorem dense_coordinates (b : Basis I ℚ F) :
    DenseRange (fun x : F => fun i => real b i x) := by
  have sur := mulVec_surjective_iff_isUnit.mpr (coordinates_unit b)
  have ct : Continuous (coordinates b).mulVec := by
    apply continuous_pi
    intro i
    simp only [mulVec,dotProduct]
    fun_prop
  have dense : DenseRange (Pi.map (fun _ : I => (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  apply (sur.denseRange.comp dense ct).mono
  rintro _ ⟨r,rfl⟩
  refine ⟨∑ i, (r i : F) * b i,?_⟩
  funext j
  simp [Function.comp,Pi.map,coordinates,mulVec,dotProduct,mul_comm]

theorem approximate_root {a b : F} (pa : Positive a) (pb : Positive b) :
    ∃ t : F, Positive t ∧ ∀ σ : F →+* ℝ, (σ a + σ b - (σ t)^2)^2 < 4 * σ a * σ b := by
  classical
  let e := integralBasis F
  let J := Free.ChooseBasisIndex ℤ (𝓞 F)
  let S (i : J) := {x : J → ℝ | 0 < x i ∧
    (real e i a + real e i b - (x i)^2)^2 < 4 * real e i a * real e i b}
  have op : IsOpen (⋂ i, S i) := by
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (f := fun x : J → ℝ => (real e i a + real e i b - (x i)^2)^2)
        (by fun_prop) continuous_const)
  have ne : (⋂ i, S i).Nonempty := by
    refine ⟨fun i => Real.sqrt (real e i a + real e i b),Set.mem_iInter.mpr fun i => ?_⟩
    have pos := add_pos (pa (real e i)) (pb (real e i))
    refine ⟨Real.sqrt_pos.mpr pos,?_⟩
    rw [Real.sq_sqrt pos.le,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_pos (mul_pos (by norm_num) (pa _)) (pb _)
  obtain ⟨t,ht⟩ := (dense_coordinates e).exists_mem_open op ne
  refine ⟨t,?_,?_⟩
  · intro σ
    obtain ⟨i,rfl⟩ := (real_bijective e).surjective σ
    exact (Set.mem_iInter.mp ht i).1
  intro σ
  obtain ⟨i,rfl⟩ := (real_bijective e).surjective σ
  exact (Set.mem_iInter.mp ht i).2

theorem common_binary_plane (σ : F →+* ℝ) {a b : F} (pa : Positive a) (pb : Positive b) :
    ∃ c x y : F, Positive c ∧ x^2 + c = a ∧ y^2 + c = b := by
  obtain ⟨t,pt,ht⟩ := approximate_root pa pb
  have nt := (map_ne_zero σ).mp (pt σ).ne'
  let x := (t^2+a-b)/(2*t)
  let y := (t^2+b-a)/(2*t)
  let c := a-x^2
  have eq : 4*t^2*c = 4*a*b - (a+b-t^2)^2 := by
    unfold c x
    field_simp
    ring
  refine ⟨c,x,y,?_,by unfold c; ring,?_⟩
  · intro τ
    have h := congrArg τ eq
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat] at h
    exact pos_of_mul_pos_right (h.symm ▸ sub_pos.mpr (ht τ) : 0 < 4*(τ t)^2 * τ c)
      (by positivity)
  unfold c x y
  field_simp
  ring

end
end ACSP.QuadraticForms
