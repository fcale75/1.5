import ACSP.LargeReflection
import ACSP.OneInversionPerfect

/-! # The first two coordinate lines normally generate the rational isometry group

Write a vector as a multiple of the distinguished axis plus a vector
in its positive perpendicular. The latter can be scaled to length one.
Conjugation now puts the elementary isometry in the two-coordinate group.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module
noncomputable section
variable {F D I : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero D] [Fintype I] [DecidableEq I]
    (B : QuaternionModel F D) (d : I → Fˣ) {i j : I}
local notation "H" => B.hermitian d
local notation "e" => Pi.basisFun D I

theorem two_coordinate_step (ne : j ≠ i) (positive : ∀ k, k ≠ i → d k = 1)
    (hd : B.definite) (norm : B.NormTheorem)
    (an : ∀ x, x ≠ 0 → (H).h x x ≠ 0)
    {w : I → D} {a c : D} (p : (H).Parameter w a c) :
    ∃ g : (H).group, (g⁻¹ * p.element * g).val ∈ (H).supported (e i) (e j) := by
  let y := w - w i • e i
  have yi : y i = 0 := by simp [y,Pi.basisFun_apply]
  have decomp : w = y + w i • e i := (sub_add_cancel _ _).symm
  suffices ∃ g : (H).group, g.val (e i) = e i ∧
      ∀ x, (H).h x (e j) = 0 → (H).h (g.val x) y = 0 by
    obtain ⟨g,fix,orth⟩ := this
    refine ⟨g,?_⟩
    intro x hx hj
    have hi := (g.property x (e i)).trans hx
    rw [fix] at hi
    have perp : (H).h (g.val x) w = 0 := by
      conv => lhs; rhs; rw [decomp]
      rw [Form.add_right,Form.mul_right,hi,orth x hj,zero_mul,zero_add]
    change g.val.symm (p.element.val (g.val x)) = x
    rw [p.apply,perp,zero_mul,zero_smul,sub_zero,LinearEquiv.symm_apply_apply]
  by_cases yz : y = 0
  · exact ⟨1,rfl,fun _ _ => by simp [yz,hermitian]⟩
  obtain ⟨b,hb⟩ := B.norm_perp d i positive hd norm y yi (an y yz)
  have nb : b ≠ 0 := by intro eq; simp [eq] at hb
  have len : (H).h (b • y) (b • y) = algebraMap F D (1 : F) := by
    rw [Form.mul,Form.mul_right,← mul_assoc,hb,map_one]
  have axis : (H).h (e j) (e j) = algebraMap F D (1 : F) := by
    rw [pair_axis,positive j ne]
    simp [Pi.basisFun_apply]
  obtain ⟨g,hit,fix⟩ := Reversal.carry B one_ne_zero axis len
  refine ⟨g,fix _ ?_ ?_,?_⟩
  · rw [pair_axis]
    simp [Pi.basisFun_apply,ne]
  · rw [Form.mul_right,Form.symm,pair_axis,yi,zero_mul,star_zero,zero_mul]
  intro x hx
  have h := (g.property x (e j)).trans hx
  rw [hit,Form.mul_right] at h
  exact (mul_eq_zero.mp h).resolve_right (star_ne_zero.mpr nb)

theorem normal_two_coordinates (ne : j ≠ i) (positive : ∀ k, k ≠ i → d k = 1)
    (hd : B.definite) (norm : B.NormTheorem)
    (an : ∀ x, x ≠ 0 → (H).h x x ≠ 0) (S : Subgroup (H).group) [S.Normal]
    (sub : ∀ g : (H).group, g.val ∈ (H).supported (e i) (e j) → g ∈ S) : S = ⊤ := by
  apply HasSteps.full
  intro w a c p
  obtain ⟨g,h⟩ := B.two_coordinate_step d ne positive hd norm an p
  simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using
    (Subgroup.Normal.conj_mem (inferInstance : S.Normal) _ (sub _ h) g)

section
variable {J : Type} [Fintype J] [DecidableEq J] (c : I ⊕ J → Fˣ)

theorem normal_block (ne : j ≠ i) (positive : ∀ k, k ≠ Sum.inl i → c k = 1)
    (hd : B.definite) (norm : B.NormTheorem)
    (an : ∀ x, x ≠ 0 → (B.hermitian c).h x x ≠ 0)
    (S : Subgroup (B.hermitian c).group) [S.Normal]
    (sub : (B.block c).range ≤ S) : S = ⊤ := by
  apply B.normal_two_coordinates c (show Sum.inl j ≠ Sum.inl i from fun h => ne (Sum.inl.inj h))
    positive hd norm an S
  exact fun _ h => sub (supported_block h)

theorem perfect_of_block [CharZero F] (ne : j ≠ i)
    (positive : ∀ k, k ≠ Sum.inl i → c k = 1)
    (hd : B.definite) (norm : B.NormTheorem)
    (perf : Group.IsPerfect (B.hermitian (c ∘ Sum.inl)).group) :
    Group.IsPerfect (B.hermitian c).group := by
  have : Nontrivial (I ⊕ J) := ⟨_,_,show Sum.inl j ≠ Sum.inl i from fun h => ne (Sum.inl.inj h)⟩
  by_cases iso : ∃ z, (B.hermitian c).h z z = 0 ∧ z ≠ 0
  · exact (B.isometry_normal c (Isotropic.normal B c iso)).1
  constructor
  apply B.normal_block c ne positive hd norm (fun x nx eq => iso ⟨x,eq,nx⟩)
  have m : (commutator (B.hermitian (c ∘ Sum.inl)).group).map (B.block c) ≤
      commutator (B.hermitian c).group := by
    rw [commutator_def,Subgroup.map_commutator,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  rwa [Group.IsPerfect.commutator_eq_top,Subgroup.map_top] at m

end
end
end ACSP.Hermitian.QuaternionModel
