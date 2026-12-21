import ACSP.HeckeInterpolation

/-! # One prime of the opposite sign works on a whole finite family

Use an open neighbourhood of an inertia translate of Frobenius. A ball of
radius |2| in each coordinate suffices, even over a nondiscrete valuation.
-/
namespace ACSP.Hecke
open OddDivision Filter Topology
noncomputable section
variable {G I J Q K k : Type} [Group G] [TopologicalSpace G] [NormedField K]
    [IsUltrametricDist K] [CharZero K] [Field k] [CharP k 2] [Finite I] [Finite J]
    {fr : Q → G} {H : Subgroup G} {T : Q → Module.End K (I → K)}
    (σ : order K →+* k) (η : G →* C2) (lc : IsLocallyConstant η)
    (ram : ∃ a ∈ H, bit (η a) = true) (dense : Dense {g | ∃ q, IsConj g (fr q)})

include lc ram dense in
theorem interpolated_sign (x : J → I → K)
    (mem : ∀ j, x j ∈ interpolated fr H T)
    (y : Q → J → I → order K) (lift : ∀ q j i, (y q j i).val = T q (x j) i)
    (q : Q) :
    ∃ r, bit (η (fr r)) = !(bit (η (fr q))) ∧ ∀ j i, σ (y r j i) = σ (y q j i) := by
  change ∀ j, ∃ f : G → I → K, (∀ i, Continuous (fun g => f g i)) ∧
    (∀ a b, IsConj a b → f a = f b) ∧ (∀ a ∈ H, ∀ g, f (a*g) = f g) ∧
    ∀ q, f (fr q) = T q (x j) at mem
  choose f ct conj inv eq using mem
  obtain ⟨a,ha,sign⟩ := ram
  let b := a * fr q
  have close : ∀ᶠ z in 𝓝 b, ∀ j i, ‖f j z i - f j (fr q) i‖ < ‖(2 : K)‖ := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    have c := ((ct j i).sub (continuous_const (y := f j (fr q) i))).norm
    apply c.continuousAt.eventually (gt_mem_nhds _)
    simp [b,inv j a ha]
  have same : ∀ᶠ z in 𝓝 b, η z = η b := (lc.isOpen_fiber _).mem_nhds rfl
  obtain ⟨z,⟨near,sg⟩,r,hr⟩ := mem_closure_iff_nhds.mp (dense b) _ (close.and same)
  have e : η (fr r) = η z := by
    obtain ⟨u,hu⟩ := isConj_iff.mp (η.map_isConj hr)
    rw [← hu,mul_comm u,mul_assoc,mul_inv_cancel,mul_one]
  refine ⟨r,?_,fun j i => ?_⟩
  · rw [e,sg,show b = a * fr q from rfl,map_mul,bit_mul,sign]
    cases bit (η (fr q)) <;> rfl
  have diff : (2 : order K) ∣ y r j i - y q j i := by
    apply (divisible two_ne_zero).mpr
    have h := near j i
    rw [conj j _ _ hr,eq,eq] at h
    change ‖(y r j i).val - (y q j i).val‖ ≤ _
    rw [lift,lift,← one_add_one_eq_two (R := order K),
      Subring.coe_add,Subring.coe_one,one_add_one_eq_two]
    exact h.le
  obtain ⟨c,hc⟩ := diff
  apply sub_eq_zero.mp
  rw [← map_sub,hc,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]

end
end ACSP.Hecke
