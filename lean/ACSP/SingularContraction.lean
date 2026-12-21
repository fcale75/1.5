import ACSP.SingularPullback

/-! # Integration of singular one-cocycles on a contractible space

Cut a homotopy square along its diagonal. The two cocycle identities
express the integral along a path as the difference of two integrals
along the contraction paths.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {Y k : Type} [TopologicalSpace Y] [Field k]

private def lowerSquare : C(triangle,I × I) :=
  ⟨fun z => (⟨z.val.1 + z.val.2,add_nonneg z.property.1 z.property.2.1,z.property.2.2⟩,
    ⟨z.val.2,z.property.2.1,(le_add_of_nonneg_left z.property.1).trans z.property.2.2⟩),
    by fun_prop⟩

private def upperSquare : C(triangle,I × I) :=
  ⟨fun z => (lowerSquare z).swap,by fun_prop⟩

theorem square_integral (w : cocycles Y k) (s : C(I × I,Y)) :
    w.val ⟨fun x => s (x,0),by fun_prop⟩ + w.val ⟨fun y => s (1,y),by fun_prop⟩ =
    w.val ⟨fun y => s (0,y),by fun_prop⟩ + w.val ⟨fun x => s (x,1),by fun_prop⟩ := by
  have a : lowerSquare.comp e₀₁ = ⟨fun x => (x,0),by fun_prop⟩ := by
    ext x <;> simp [lowerSquare,e₀₁]
  have b : lowerSquare.comp e₁₂ = ⟨fun x => (1,x),by fun_prop⟩ := by
    ext x <;> simp [lowerSquare,e₁₂]
  have c : upperSquare.comp e₀₁ = ⟨fun x => (0,x),by fun_prop⟩ := by
    ext x <;> simp [upperSquare,lowerSquare,e₀₁]
  have d : upperSquare.comp e₁₂ = ⟨fun x => (x,1),by fun_prop⟩ := by
    ext x <;> simp [upperSquare,lowerSquare,e₁₂]
  have diag : lowerSquare.comp e₀₂ = upperSquare.comp e₀₂ := by
    ext x <;> simp [upperSquare,lowerSquare,e₀₂]
  have h := w.property (s.comp lowerSquare)
  have g := w.property (s.comp upperSquare)
  simp only [ContinuousMap.comp_assoc,a,b,c,d,diag] at h g
  exact h.trans g.symm

theorem constant_integral (w : cocycles Y k) (y : Y) :
    w.val (ContinuousMap.const I y) = 0 := by
  have h : w.val (ContinuousMap.const I y) + w.val (ContinuousMap.const I y) =
      w.val (ContinuousMap.const I y) := w.property (ContinuousMap.const triangle y)
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem integrate_contraction [ContractibleSpace Y] (w : cocycles Y k) :
    ∃ u : Y → k, ∀ p : C(I,Y), w.val p = u (p 1) - u (p 0) := by
  obtain ⟨y,⟨H⟩⟩ := id_nullhomotopic Y
  let h (z : Y) : C(I,Y) := ⟨fun x => H (x,z),by fun_prop⟩
  refine ⟨fun z => -w.val (h z),fun p => ?_⟩
  let s : C(I × I,Y) := ⟨fun z => H (z.2,p z.1),by fun_prop⟩
  have a : (⟨fun x => s (x,0),by fun_prop⟩ : C(I,Y)) = p := by
    ext x
    exact H.map_zero_left _
  have b : (⟨fun x => s (x,1),by fun_prop⟩ : C(I,Y)) = ContinuousMap.const I y := by
    ext x
    exact H.map_one_left _
  have eq := square_integral w s
  rw [a,b,constant_integral,add_zero] at eq
  change w.val p + w.val (h (p 1)) = w.val (h (p 0)) at eq
  linear_combination eq

end
end ACSP.Picard.Singular
