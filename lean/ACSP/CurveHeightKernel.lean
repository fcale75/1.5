import ACSP.CurveHeightFiber

/-! # The number of geometric points killed by a nonzero map is bounded by its height -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable {f : AddMonoid.End (Points k)} {a b : k[X]} [IsAlgClosed k]

theorem OnAffine.fiber_ne (h : OnAffine f a b) (nb : b ≠ 0) (c : k) : a - C c * b ≠ 0 := by
  intro z
  apply varies f c
  filter_upwards [h.values nb,num_cofinite.eventually
    (eventually_eval_ne_zero_cofinite nb)] with P hp n
  refine ⟨hp.2.1,mul_right_cancel₀ n ?_⟩
  rw [← hp.2.2,sub_eq_zero.mp z,eval_mul,eval_C]

theorem BoundedX.kernel {n : ℕ} (bound : BoundedX f n) (nz : f ≠ 0)
    (V : Type) [Finite V] (v : V → Points k) (inj : Function.Injective v)
    (kill : ∀ i, f (v i) = 0) : Nat.card V ≤ n := by
  obtain ⟨a,b,h,nb,l,r⟩ := bound.resolve_left nz
  have := points_infinite k
  have move : ∀ᶠ P : Points k in cofinite, ∀ i : V, den (P+v i) = 1 ∧
      den (f (P+v i)) = 1 ∧ a.eval (num (P+v i)) =
        num (f (P+v i)) * b.eval (num (P+v i)) :=
    eventually_all.mpr fun i => (show Function.Injective (fun P => P+v i) from
      fun _ _ => add_right_cancel).tendsto_cofinite.eventually (h.values nb)
  obtain ⟨P,⟨_,hd,_⟩,good⟩ := ((h.values nb).and move).exists
  let p := a - C (num (f P)) * b
  have in_roots (i : V) : num (P+v i) ∈ p.rootSet k := by
    apply (mem_rootSet_of_ne (h.fiber_ne nb (num (f P)))).mpr
    have e := (good i).2.2
    rw [map_add,kill,add_zero] at e
    simpa [sub_eq_zero] using e
  let j : V → p.rootSet k := fun i => ⟨_,in_roots i⟩
  have ji : Function.Injective j := by
    intro i t eq
    rcases same_num (good i).1 (good t).1 (congrArg Subtype.val eq) with e|e
    · exact inj (add_left_cancel e)
    have q := congrArg f e
    rw [map_neg,map_add,map_add,kill,kill,add_zero] at q
    rw [two _ (neg_eq_iff_add_eq_zero.mp q.symm)] at hd
    exact (zero_ne_one hd).elim
  apply (Nat.card_le_card_of_injective j ji).trans
  have bad : Nat.card (p.rootSet k) ≤ p.natDegree := p.ncard_rootSet_le k
  apply bad.trans
  apply (natDegree_sub_le _ _).trans
  refine max_le l (natDegree_mul_le.trans ?_)
  simpa using r

end
end ACSP.Inversion.HamiltonCurve.Abscissa
