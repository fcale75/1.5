import ACSP.NormalForms

/-!
# The rational isometry group has no nontrivial finite quotient

The norm-one torus on one coordinate injects into the group modulo
its center. The elements (t+i)/(t−i) already give an infinite family.
Thus no calculation of the order of the center is required.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section

variable {F D : Type} [Field F] [CharZero F] [DivisionRing D] [StarRing D]
    [Algebra F D] (B : QuaternionModel F D)

include B in
theorem infinite_unitary : Infinite (unitary D) := by
  let := B.field_condition
  let z : F → QuadraticAlgebra F B.a 0 := fun t => ⟨t,1⟩
  have nz (t : F) : z t ≠ 0 := fun h => one_ne_zero (congrArg QuadraticAlgebra.im h)
  let u (t : F) := z t / star (z t)
  have unit (t : F) : B.quad (u t) ∈ unitary D := by
    have e : u t * star (u t) = 1 := by
      unfold u
      rw [star_div₀,star_star,div_mul_div_comm,mul_comm (star (z t)),div_self]
      exact mul_ne_zero (nz t) (star_ne_zero.mpr (nz t))
    have h : B.quad (u t) * star (B.quad (u t)) = 1 := by
      rw [← B.quad_conj,← map_mul,e,map_one]
    exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h,h⟩
  let f : F → unitary D := fun t => ⟨_,unit t⟩
  apply Infinite.of_injective f
  intro s t h
  have e : u s = u t := B.quad_injective (congrArg Subtype.val h)
  have eq := (div_eq_div_iff (star_ne_zero.mpr (nz s)) (star_ne_zero.mpr (nz t))).mp e
  have im := congrArg QuadraticAlgebra.im eq
  simp [z] at im
  linear_combination -im / 2

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] [CharZero D]
    (d : I → Fˣ) {G : Type} [Group G] [Finite G]

theorem trivial_finite_image (normal : CentralOrFull (B.hermitian d).group)
    (f : (B.hermitian d).group →* G) (x : (B.hermitian d).group) : f x = 1 := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  rcases normal f.ker inferInstance with c | all
  · have inj : Function.Injective (f.comp (B.axis d i)) := by
      intro a b h
      by_contra n
      refine B.axis_noncentral d ne (inv_mul_eq_one.ne.mpr n) (c ?_)
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv]
      exact inv_mul_eq_one.mpr h
    have := B.infinite_unitary
    have : Finite (unitary D) := Finite.of_injective _ inj
    exact (not_finite (unitary D)).elim
  exact MonoidHom.mem_ker.mp (show x ∈ f.ker from all.symm ▸ Subgroup.mem_top x)

variable {B} {V : Type} [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    {H : Form D V} {σ : F →+* ℝ} {e : V} {a : F} {m : ℕ}

theorem Signature.trivial_finite_image (sig : Signature H σ e a) (norm : B.NormTheorem)
    (dim : 3 + m = finrank D V) (normal : CentralOrFull H.group)
    (f : H.group →* G) (x : H.group) : f x = 1 := by
  let α := sig.coordinates norm dim
  have normal' : CentralOrFull (B.hermitian (sig.diagonal m)).group := by
    intro N n
    have : (N.map α.toMonoidHom).Normal := n.map α.toMonoidHom α.surjective
    rcases normal _ this with c | all
    · refine Or.inl fun y hy => Subgroup.mem_center_iff.mpr fun g => α.injective ?_
      rw [map_mul,map_mul]
      exact Subgroup.mem_center_iff.mp (c ⟨y,hy,rfl⟩) _
    exact Or.inr (Subgroup.map_injective α.injective
      (all.trans (by rw [Subgroup.map_top,MonoidHom.range_eq_top.mpr α.surjective])))
  obtain ⟨y,rfl⟩ := α.surjective x
  exact B.trivial_finite_image _ normal' (f.comp α.toMonoidHom) y

end
end ACSP.Hermitian.QuaternionModel
