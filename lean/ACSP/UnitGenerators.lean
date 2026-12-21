import ACSP.LocalComponent

/-!
# Compact generators at a prescribed place

For an integral nonzero element x, some power of the uniformizer
times its inverse is integral. Each division of x by the uniformizer
decreases this bound by one, until an integral unit is reached.
-/
namespace ACSP.Balls.OddPlace
noncomputable section

variable {T k : Type} [Group T] [TopologicalSpace T] [Field k]
    {Δ : Subgroup T} (v : OddPlace T k Δ)

def unitsMap : v.Oˣ →* v.Pˣ := Units.map v.O.subtype.toMonoidHom

theorem in_units (x : v.Pˣ) (hx : x.val ∈ v.O) (hi : x.inv ∈ v.O) :
    x ∈ Set.range v.unitsMap := by
  let u : v.Oˣ :=
    { val := ⟨_,hx⟩
      inv := ⟨_,hi⟩
      val_inv := Subtype.ext x.val_inv
      inv_val := Subtype.ext x.inv_val }
  exact ⟨u,Units.ext rfl⟩

theorem in_monoid (units : ∀ a, v.red a ≠ 0 → IsUnit a)
    (D : Submonoid v.Pˣ) (pos : v.π ∈ D) (neg : v.π⁻¹ ∈ D)
    (inc : Set.range v.unitsMap ⊆ D) (x : v.Pˣ) (hx : x.val ∈ v.O)
    (n : ℕ) (bound : v.π.val^n * x.inv ∈ v.O) : x ∈ D ∧ x⁻¹ ∈ D := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_mul] at bound
    exact ⟨inc (v.in_units x hx bound),inc (v.in_units x⁻¹ bound hx)⟩
  | succ n ih =>
    by_cases z : v.red ⟨_,hx⟩ = 0
    · let y := v.π⁻¹ * x
      have hy : y.val ∈ v.O := v.ker _ z
      have small : v.π.val^n * y.inv ∈ v.O := by
        change v.π.val^n * (x.inv * v.π.val) ∈ v.O
        rw [mul_comm x.inv,← mul_assoc,← pow_succ]
        exact bound
      obtain ⟨mem,inv⟩ := ih y hy small
      have eq : x = v.π * y := (mul_inv_cancel_left _ x).symm
      rw [eq,mul_inv_rev]
      exact ⟨D.mul_mem pos mem,D.mul_mem inv neg⟩
    · obtain ⟨u,hu⟩ := units _ z
      have h : v.unitsMap u = x := Units.ext (congrArg Subtype.val hu)
      rw [← h,← map_inv]
      exact ⟨inc ⟨_,rfl⟩,inc ⟨_,rfl⟩⟩

variable [TopologicalSpace v.P] [IsTopologicalRing v.P] [T2Space v.P] [CompactSpace v.O]

theorem generators (units : ∀ a, v.red a ≠ 0 → IsUnit a) :
    ∃ S : Set v.Pˣ, IsCompact S ∧ 1 ∈ S ∧ Submonoid.closure S = ⊤ := by
  let S := insert v.π (insert v.π⁻¹ (Set.range v.unitsMap))
  have ct : Continuous v.unitsMap := Units.continuous_map
    (f := v.O.subtype.toMonoidHom) continuous_subtype_val
  have inc (u : v.Oˣ) : v.unitsMap u ∈ S := .inr (.inr ⟨u,rfl⟩)
  refine ⟨S,((isCompact_range ct).insert _).insert _,by simpa using inc 1,?_⟩
  let D := Submonoid.closure S
  have both (x : v.Pˣ) (hx : x.val ∈ v.O) : x ∈ D ∧ x⁻¹ ∈ D := by
    obtain ⟨n,h⟩ := v.large x.inv
    rw [← pow_mul] at h
    exact v.in_monoid units D (Submonoid.subset_closure (.inl rfl))
      (Submonoid.subset_closure (.inr (.inl rfl)))
      (fun _ hu => Submonoid.subset_closure (.inr (.inr hu))) x hx _ h
  apply (Submonoid.eq_top_iff' _).mpr
  intro x
  rcases v.val x.val with h|h
  · exact (both x h).1
  rw [← Units.val_inv_eq_inv_val] at h
  simpa only [inv_inv] using (both x⁻¹ h).2

end
end ACSP.Balls.OddPlace
