import ACSP.SingleDenominator

/-!
# A common rational change of basis of determinant one

Approximate transvections at one finite place by rational ones integral
at all other finite places. Multiplying these approximants clears the
exceptional places of a family of determinant-one matrices one by one.
-/
namespace ACSP.Arithmetic.SplitApprox
open Topology NumberField IsDedekindDomain Filter Hermitian HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" => v.adicCompletion F
local notation "ι" => algebraMap F (v.adicCompletion F)

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "SL" => SpecialLinearGroup I
local notation "Mat" => Matrix I I

def integral (g : Mat K) : Prop := ∀ i j, g i j ∈ v.adicCompletionIntegers F

omit [Fintype I] in
theorem integral_one : integral (I := I) v 1 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

omit [DecidableEq I] in
theorem integral_mul {g h : Mat K} (hg : integral v g) (hh : integral v h) :
    integral v (g*h) := by
  intro i j
  exact (v.adicCompletionIntegers F).toSubring.sum_mem fun l _ =>
    (v.adicCompletionIntegers F).toSubring.mul_mem (hg i l) (hh l j)

omit [DecidableEq I] in
theorem open_integral : IsOpen {g : Mat K | integral v g} := by
  change IsOpen {g : Mat K | ∀ i j, g i j ∈ v.adicCompletionIntegers F}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (Valued.isOpen_integer _).preimage (continuous_apply_apply i j)

def atPlace : SL F →* Mat K :=
  SpecialLinearGroup.coeMonoidHom.comp (SpecialLinearGroup.map (ι))

def away : Submonoid (SL F) where
  carrier := {g | ∀ w : Pl, w ≠ v → integral w (atPlace w g)}
  one_mem' w _ := by rw [map_one]; exact integral_one w
  mul_mem' a b w ne := by rw [map_mul]; exact integral_mul w (a w ne) (b w ne)

def approx : Submonoid (Mat K) := ((away (I := I) v).map (atPlace v)).topologicalClosure

theorem transvection {i j : I} (ne : i ≠ j) (a : K) :
    (SpecialLinearGroup.transvection ne a).val ∈ approx v := by
  apply mem_closure_iff.mpr
  intro U op mem
  let f (x : K) : Mat K := 1 + single i j x
  have ct : Continuous f := by
    apply continuous_matrix
    intro b c
    simp only [f,Matrix.add_apply,single_apply]
    split_ifs
    · exact continuous_const.add continuous_id
    exact continuous_const
  obtain ⟨x,hx,h⟩ := scalar v (f ⁻¹' U) (op.preimage ct) ⟨a,mem⟩
  let g := SpecialLinearGroup.transvection ne x
  have e (w : Pl) : atPlace w g = 1 + single i j (algebraMap F (w.adicCompletion F) x) := by
    change (algebraMap F (w.adicCompletion F)).mapMatrix g.val = _
    rw [show g.val = 1 + single i j x from rfl,map_add,map_one]
    ext b c
    simp [RingHom.mapMatrix_apply,single_apply]
  refine ⟨atPlace v g,by rw [e]; exact hx,g,?_,rfl⟩
  intro w nw b c
  rw [e,Matrix.add_apply,single_apply]
  apply (w.adicCompletionIntegers F).toSubring.add_mem (integral_one (I := I) w b c)
  split
  · exact h w nw
  exact (w.adicCompletionIntegers F).toSubring.zero_mem

variable [Nontrivial I]

theorem local_sl (g : SL K) : g.val ∈ approx v := by
  apply SpecialLinearGroup.diagonal_transvection_induction' _ g
  · intro i j h a ha
    rw [SplitSL.diag_eq h ha,SplitSL.w,SplitSL.w,_root_.mul_inv_rev,_root_.mul_inv_rev,
      SpecialLinearGroup.transvection_inv,SpecialLinearGroup.transvection_inv]
    simp only [SpecialLinearGroup.coe_mul]
    repeat' first | apply Submonoid.mul_mem | exact transvection v _ _
  · exact fun _ _ h a => transvection v h a
  · intro x y hx hy
    exact (approx v).mul_mem hx hy

theorem correct (g : SL K) :
    ∃ x : SL F, integral v (g.val * atPlace v x) ∧ x ∈ away v := by
  have op := (open_integral (I := I) v).preimage
    (show Continuous (fun y : Mat K => g.val * y) from continuous_const.mul continuous_id)
  have h : (g⁻¹).val ∈ (fun y => g.val * y) ⁻¹' {z : Mat K | integral v z} := by
    change integral v (g.val * (g⁻¹).val)
    rw [← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one]
    exact integral_one v
  obtain ⟨_,int,x,out,rfl⟩ := mem_closure_iff.mp (local_sl v g⁻¹) _ op h
  exact ⟨x,int,out⟩

theorem simultaneous (g : ∀ v : Pl, SL (v.adicCompletion F))
    (almost : ∀ᶠ v : Pl in cofinite, integral v (g v).val) :
    ∃ x : SL F, ∀ v : Pl, integral v ((g v).val * atPlace v x) := by
  classical
  suffices aux : ∀ s : Set Pl, s.Finite → (∀ v ∉ s, integral v (g v).val) →
      ∃ x : SL F, ∀ v : Pl, integral v ((g v).val * atPlace v x) from
    aux _ (eventually_cofinite.mp almost) fun _ h => not_not.mp h
  clear almost
  intro s fin
  induction s,fin using Set.Finite.induction_on generalizing g with
  | empty =>
    intro h
    refine ⟨1,fun v => ?_⟩
    rw [map_one,mul_one]
    exact h v (Set.notMem_empty _)
  | @insert v s hv fs ih =>
    intro h
    obtain ⟨x,hx,away⟩ := correct v (g v)
    let y : ∀ w : Pl, SL (w.adicCompletion F) :=
      fun w => g w * SpecialLinearGroup.map (algebraMap F (w.adicCompletion F)) x
    have small (w : Pl) (hw : w ∉ s) : integral w (y w).val := by
      by_cases e : w = v
      · subst w
        exact hx
      exact integral_mul w (h w (by simp [e,hw])) (away w e)
    obtain ⟨z,hz⟩ := ih y small
    refine ⟨x*z,fun w => ?_⟩
    rw [map_mul,← mul_assoc]
    exact hz w

end
end ACSP.Arithmetic.SplitApprox
