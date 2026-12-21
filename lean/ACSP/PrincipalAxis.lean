import ACSP.DivisionOrder

/-!
# A noncentral principal axis element

Let z be a quaternion not fixed by conjugation. For every n,
y = 1 + pⁿ z differs from its conjugate, so y is nonzero and
conjugate(y)/y is a nonidentity norm-one element. Take n large
enough for membership in the principal group.
-/
namespace ACSP.OddDivision
open Hermitian Filter Topology

variable {D : Type} [NormedDivisionRing D] [StarRing D] [NormedStarGroup D]
    {p : ℕ}

theorem small_norm_one (comm : ∀ x : D, Commute x (star x)) (nontrivial : ∃ z : D, star z ≠ z)
    (nz : (p:D) ≠ 0) (decay : ‖(p:D)‖ < 1) :
    ∃ u : unitary D, u ≠ 1 ∧ ‖u.val - 1‖ ≤ ‖(p:D)‖ := by
  obtain ⟨z,hz⟩ := nontrivial
  let y := fun n : ℕ => 1 + (p:D)^n * z
  have limit : Tendsto y atTop (𝓝 1) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x := (1:D))).add
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one decay).mul_const z)
  have ratios : Tendsto (fun n => star (y n) * (y n)⁻¹) atTop (𝓝 1) := by
    simpa only [star_one,inv_one,mul_one] using limit.star.mul (limit.inv₀ one_ne_zero)
  obtain ⟨n,hn⟩ := (ratios.eventually (Metric.ball_mem_nhds 1 (norm_pos_iff.mpr nz))).exists
  have diff : star (y n) ≠ y n := by
    intro e
    unfold y at e
    rw [star_add,star_one,star_mul,star_pow,star_natCast,
      ← ((Nat.cast_commute p (star z)).pow_left n).eq] at e
    exact hz (mul_left_cancel₀ (pow_ne_zero n nz) (add_left_cancel e))
  have hy : y n ≠ 0 := by intro h; exact diff (by rw [h,star_zero])
  let u := star (y n) * (y n)⁻¹
  have norm : u * star u = 1 := rational_norm comm hy
  have mem : u ∈ unitary D := ⟨(comm u).eq.symm.trans norm,norm⟩
  refine ⟨⟨u,mem⟩,?_,(show ‖u - 1‖ < ‖(p:D)‖ by
    rw [← dist_eq_norm_sub]; exact hn).le⟩
  intro eq
  exact diff ((mul_inv_eq_one₀ hy).mp (congrArg Subtype.val eq))

variable {F T I : Type*} [Field F] [CharZero F] [CharZero D] [Algebra F D]
    [IsUltrametricDist D] [Group T] [TopologicalSpace T]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D)
    (d : I → Fˣ) {i l : I} (j : unitary D →* T)

theorem principal_axis (other : i ≠ l) (ct : Continuous j)
    (odd : Odd p) (decay : ‖(p:D)‖ < 1) :
    ∃ u : unitary D, Principal (j u) ∧
      B.axis d i u ∉ Subgroup.center (B.hermitian d).group := by
  have nz : (p:D) ≠ 0 := Nat.cast_ne_zero.mpr (by obtain ⟨k,hk⟩ := odd; omega)
  obtain ⟨u,ne,small⟩ := small_norm_one B.comm B.nontriv nz decay
  exact ⟨u,principal_of_small j ct odd nz decay u small,B.axis_noncentral d other ne⟩

end ACSP.OddDivision
