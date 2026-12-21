import ACSP.OddFrobenius

/-!
# Lifting a square of a unit at an odd place

Minimize the norm of x²−a on the compact ring of integers.
A root in the residue field gives a minimum below one. If that
minimum were positive, one Newton step would decrease it.
-/
namespace ACSP.Balls
open IsLocalRing
noncomputable section
variable {P : Type} [NontriviallyNormedField P] {O : Subring P} [IsLocalRing O]

theorem small_iff (ball : ∀ x : P, x ∈ O ↔ ‖x‖ ≤ 1) (x : O) :
    residue O x = 0 ↔ ‖x.val‖ < 1 := by
  rw [← not_iff_not,not_lt]
  change residue O x ≠ 0 ↔ _
  rw [residue_ne_zero_iff_isUnit]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h.exists_right_inv
    have eq : x.val * y.val = 1 := congrArg Subtype.val hy
    exact le_trans (show 1 ≤ ‖x.val‖ * ‖y.val‖ by rw [← norm_mul,eq,norm_one])
      (mul_le_of_le_one_right (norm_nonneg _) ((ball _).mp y.property))
  intro h
  have mem := (ball x.val⁻¹).mpr (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
  have ne := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h)
  exact IsUnit.of_mul_eq_one (⟨_,mem⟩ : O) (Subtype.ext (mul_inv_cancel₀ ne))

theorem lift_square [CompactSpace O] (ball : ∀ x : P, x ∈ O ↔ ‖x‖ ≤ 1)
    (two : IsUnit (2:O)) {a : O} (unit : IsUnit a) (sq : IsSquare (residue O a)) :
    IsSquare a.val := by
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp sq
  obtain ⟨y,rfl⟩ := residue_surjective b
  let d : O → O := fun x => x^2-a
  have small : ‖(d y).val‖ < 1 := (small_iff ball _).mp (by
    simp only [d,map_sub,map_pow,hb,sub_self])
  have ct : Continuous (fun x : O => ‖(d x).val‖) :=
    ((continuous_subtype_val.pow 2).sub continuous_const).norm
  obtain ⟨x,_,min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ct.continuousOn
  have bd : ‖(d x).val‖ < 1 := lt_of_le_of_lt (min (Set.mem_univ y)) small
  have red := (small_iff ball _).mpr bd
  have ux : IsUnit x := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro e
    have nz := (residue_ne_zero_iff_isUnit _).mpr unit
    simp only [d,map_sub,map_pow,e,zero_pow (by decide : 2 ≠ 0),zero_sub,neg_eq_zero] at red
    exact nz red
  obtain ⟨u,hu⟩ := (two.mul ux).exists_right_inv
  by_cases z : (d x).val = 0
  · exact (isSquare_iff_exists_sq _).mpr ⟨x.val,(sub_eq_zero.mp z).symm⟩
  let t := x - d x * u
  have eq : d t = d x ^ 2 * u^2 := by
    unfold t d
    linear_combination -(x^2-a)*hu
  have lt : ‖(d t).val‖ < ‖(d x).val‖ := by
    rw [eq,Subring.coe_mul,Subring.coe_pow,Subring.coe_pow,norm_mul,norm_pow,norm_pow]
    apply lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) ((ball _).mp u.property)))
    rw [pow_two]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr z) bd
  exact (lt.not_ge (min (Set.mem_univ t))).elim

open TwoLines Matrix
variable {k T F Ω W : Type} [Field k] [Group T] [Field F] [Field Ω] [Algebra F Ω] [Group W]
    [CharZero P] [ProperSpace P] [TotallyDisconnectedSpace P]
    {D : Local k T P} {θ : T ≃* T} {a : Fˣ} {ε : TwoLines.Quadratic Gal(Ω/F)}
    {j : W →* Gal(Ω/F)} {φ : Gal(Ω/F)}

theorem Conjugation.inert_of_frobenius (E : Conjugation D θ) (f : ℕ)
    (ring : ∀ x : P, x ∈ D.d.O ↔ ‖x‖ ≤ 1)
    (L : LocalEmbedding j P) (det : L.base a.val = -E.multiplier f)
    (lift : φ ∈ j.range) (root : RootCharacter ε a) (inert : ε φ ≠ 1) :
    E.Inert f := by
  let _ := D.d.compact
  have two : IsUnit (2:D.d.O) := by
    refine IsUnit.of_mul_eq_one (⟨_,D.half⟩ : D.d.O) (Subtype.ext ?_)
    change D.d.O.subtype 2 * (2:P)⁻¹ = 1
    rw [map_ofNat,mul_inv_cancel₀ two_ne_zero]
  let b : D.d.O := ⟨E.B.val.det,E.det⟩
  have ub : IsUnit b :=
    IsUnit.of_mul_eq_one (⟨_,E.inv⟩ : D.d.O)
      (Subtype.ext (mul_inv_cancel₀ (isUnit_iff_isUnit_det _ |>.mp E.B.isUnit).ne_zero))
  let u : D.d.O := ⟨_,E.integral_multiplier f⟩
  have eq : u = 2^f * b := by
    apply Subtype.ext
    change E.multiplier f = D.d.O.subtype (2^f*b)
    rw [map_mul,map_pow,map_ofNat,multiplier,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  have unit : IsUnit (-u) := (show IsUnit u by rw [eq]; exact (two.pow f).mul ub).neg
  intro square
  have sq : IsSquare (residue D.d.O (-u)) := by rw [map_neg]; exact square
  have h := lift_square ring two unit sq
  apply inert
  obtain ⟨g,rfl⟩ := lift
  exact (root.split_iff L).mpr (by rw [det]; exact h) g

end
end ACSP.Balls
