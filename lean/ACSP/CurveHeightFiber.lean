import ACSP.CurveHeightMultiple

/-! # Translating a finite subset of the kernel into a single affine fiber -/
namespace ACSP.Inversion.HamiltonCurve.Abscissa
open WeierstrassCurve Polynomial Filter
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

variable {f : AddMonoid.End (Points k)} {a b : k[X]} [IsAlgClosed k]

theorem points_infinite (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    Infinite (Points k) := by
  apply Infinite.of_surjective (num : Points k → k)
  intro x
  obtain ⟨y,h⟩ := all_x x
  exact ⟨Affine.Point.some x y h,rfl⟩

theorem num_cofinite : Tendsto (num : Points k → k) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro x
  obtain ⟨y,h⟩ := all_x x
  let P := Affine.Point.some x y h
  apply (Set.Finite.insert (0 : Points k) ((Set.finite_singleton (-P)).insert P)).subset
  intro Z eq
  cases Z with
  | zero => exact Set.mem_insert _ _
  | some z t g =>
    have e : z = x := eq
    subst z
    exact Set.mem_insert_of_mem _ (show _ ∈ ({P,-P} : Set (Points k)) from
      (Set.mem_insert_iff.mpr (one_fiber h g)))

omit [IsAlgClosed k] in
theorem same_num {P Q : Points k} (hp : den P = 1) (hq : den Q = 1)
    (e : num P = num Q) : P = Q ∨ P = -Q := by
  cases Q with
  | zero => exact (zero_ne_one hq).elim
  | some x y h => exact from_num h (by rw [hp,mul_one]; exact e)

theorem OnAffine.values (h : OnAffine f a b) (nb : b ≠ 0) :
    ∀ᶠ P : Points k in cofinite, den P = 1 ∧ den (f P) = 1 ∧
      a.eval (num P) = num (f P) * b.eval (num P) := by
  filter_upwards [eventually_cofinite_ne (0 : Points k),num_cofinite.eventually h,
    num_cofinite.eventually (eventually_eval_ne_zero_cofinite nb)] with P nz hp ne
  cases P with
  | zero => exact (nz rfl).elim
  | some x y g =>
    let P := Affine.Point.some x y g
    obtain ⟨r,_,l,q⟩ := hp y g
    have hd : den (f P) = 1 := by
      cases e : f P with
      | some => rfl
      | zero =>
        change b.eval x = r * den (f P) at q
        rw [e] at q
        exact (ne (q.trans (mul_zero r))).elim
    refine ⟨rfl,hd,?_⟩
    change a.eval x = num (f P) * b.eval x
    change a.eval x = r * num (f P) at l
    change b.eval x = r * den (f P) at q
    rw [l,q,hd,mul_one,mul_comm]

theorem varies (f : AddMonoid.End (Points k)) (c : k)
    (fixed : ∀ᶠ P : Points k in cofinite, den (f P) = 1 ∧ num (f P) = c) : False := by
  have := points_infinite k
  obtain ⟨R,hr,_⟩ := fixed.exists
  have nz : f R ≠ 0 := by intro e; rw [e] at hr; exact zero_ne_one hr
  have move (Q : Points k) := (show Function.Injective (fun x => x+Q) from
    fun _ _ => add_right_cancel).tendsto_cofinite.eventually fixed
  obtain ⟨P,⟨a,h⟩,⟨b,j⟩,d,l⟩ := (fixed.and ((move R).and (move (-R)))).exists
  have ep := same_num b a (j.trans h.symm)
  have em := same_num d a (l.trans h.symm)
  rw [map_add] at ep
  rw [map_add,map_neg] at em
  have u := ep.resolve_left fun e => nz (add_left_cancel (e.trans (add_zero _).symm))
  have v := em.resolve_left fun e => nz (neg_eq_zero.mp (add_left_cancel (e.trans (add_zero _).symm)))
  exact nz (two _ (neg_eq_iff_add_eq_zero.mp (add_left_cancel (v.trans u.symm))))

end
end ACSP.Inversion.HamiltonCurve.Abscissa
