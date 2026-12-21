import ACSP.SmoothAdelic

/-! # A maximum principle in characteristic zero

On a finite set, if every state is accessible in one step then a
harmonic function is constant. Moreover a constant in the image of
the difference operator vanishes. Apply rational linear functionals
so that no order or absolute value on the coefficient field is needed.
-/
namespace ACSP.ClassSet
noncomputable section
variable {I J K E : Type} [Fintype J] [Field K] [CharZero K]
    [AddCommGroup E] [Module K E]

private theorem reaches_max (x : I → ℚ) (fin : (Set.range x).Finite) (a : I) :
    ∃ b, ∀ i, x i ≤ x b := by
  classical
  obtain ⟨_,hb,m⟩ := Finset.exists_max_image fin.toFinset id
    ⟨x a,fin.mem_toFinset.mpr ⟨a,rfl⟩⟩
  obtain ⟨b,rfl⟩ := fin.mem_toFinset.mp hb
  exact ⟨b,fun i => m _ (fin.mem_toFinset.mpr ⟨i,rfl⟩)⟩

theorem harmonic_constant (x : I → K) (fin : (Set.range x).Finite)
    (s : I → J → I) (cover : ∀ i k, ∃ j, x (s i j) = x k)
    (zero : ∀ i, ∑ j, (x (s i j) - x i) = 0) (a b : I) : x a = x b := by
  by_contra ne
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr ne)
  obtain ⟨i,m⟩ := reaches_max (l ∘ x) (by rw [Set.range_comp]; exact fin.image l) a
  have z := congrArg l (zero i)
  rw [map_sum,map_zero] at z
  have h (j : J) (_ : j ∈ Finset.univ) : l (x (s i j) - x i) ≤ 0 := by
    rw [map_sub]
    exact sub_nonpos.mpr (m _)
  have eq (k : I) : l (x k) = l (x i) := by
    obtain ⟨j,e⟩ := cover i k
    have t := (Finset.sum_eq_zero_iff_of_nonpos h).mp z j (Finset.mem_univ _)
    rwa [map_sub,e,sub_eq_zero] at t
  rw [map_sub,eq a,eq b,sub_self] at hl
  exact zero_ne_one hl

theorem constant_difference (x : I → K) (fin : (Set.range x).Finite)
    (s : I → J → I) (c : K) (eq : ∀ i, ∑ j, (x (s i j) - x i) = c) (a : I) :
    c = 0 := by
  by_contra ne
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ ne
  obtain ⟨i,m⟩ := reaches_max (l ∘ x) (by rw [Set.range_comp]; exact fin.image l) a
  have h : l c ≤ 0 := by
    rw [← eq i,map_sum]
    exact Finset.sum_nonpos fun j _ => by rw [map_sub]; exact sub_nonpos.mpr (m _)
  exact one_pos.not_ge (hl ▸ h : (1 : ℚ) ≤ 0)

omit [CharZero K] in
theorem adjust_by_range [FiniteDimensional K E] (L : E →ₗ[K] E)
    (h : ∀ y, L (L y) = 0 → L y = 0) (x : E) :
    ∃ z, L (x - L z) = 0 := by
  let t := L.rangeRestrict.comp L.range.subtype
  have inj : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).mpr
    rintro ⟨y,z,rfl⟩ he
    exact Subtype.ext (h z (congrArg Subtype.val he))
  obtain ⟨⟨_,z,rfl⟩,e⟩ := LinearMap.surjective_of_injective inj (L.rangeRestrict x)
  refine ⟨z,?_⟩
  rw [map_sub,sub_eq_zero]
  exact (congrArg Subtype.val e).symm

end
end ACSP.ClassSet
