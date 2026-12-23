import ACSP.DihedralReflectionFrame

/-! # Construct two positive axes in the rational case

Scale the negative vector to length −1/2. Adding it to a perpendicular
unit vector gives a vector of length 1/2 projecting to that unit vector.
-/
namespace ACSP.Hermitian.Form
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V}
open QuaternionModel Module Isotropic
variable [Algebra ℚ D] (B : QuaternionModel ℚ D)
    {σ : ℚ →+* ℝ} {u : V} {a : ℚ}
    (sur : B.NormTheorem) (sig : Signature H σ u a)
local notation "ι" => algebraMap ℚ D

include sig sur in
theorem negative_half :
    ∃ b : D, b ≠ 0 ∧ H.h (b • u) (b • u) = ι (-1/2) := by
  have neg := sig.2.1
  rw [← Rat.cast_id a,map_ratCast,Rat.cast_lt_zero] at neg
  have h : 0 < (-1/2 : ℚ) / a := div_pos_of_neg_of_neg (by norm_num) neg
  obtain ⟨b,t⟩ := norm_nonnegative B sur h.le
  have nz : b ≠ 0 := by
    intro e
    rw [e,zero_mul] at t
    exact h.ne' ((ι).injective (t.symm.trans (map_zero _).symm))
  refine ⟨b,nz,?_⟩
  rw [H.mul_right,H.mul,sig.1,← Algebra.commutes a b,mul_assoc,t,← map_mul,
    mul_div_cancel₀ _ neg.ne]

include sig sur in
theorem rational_axes [FiniteDimensional D V] (dim : 2 ≤ finrank D V) :
    ∃ x y : V, H.h x x = ι (1/2) ∧ H.h y y = 1 ∧
      H.ProjectionWitness (Submodule.span D {x}) (Submodule.span D {y}) ∧
      ∀ z : V, z ≠ 0 → H.h z x = 0 → H.h z y = 0 →
        ∀ c : ℚ, H.h z z = ι c → 0 < σ c := by
  obtain ⟨b,hb,l⟩ := negative_half B sur sig
  obtain ⟨v,vu,vv,_⟩ := unit_list (sig.rescale B sur) 1 (by omega)
  let y := v 0
  let x := y + b • u
  have yu : H.h y u = 0 := vu 0
  have yy : H.h y y = 1 := vv 0
  have e : x-y = b • u := add_sub_cancel_left _ _
  have orth : H.h (x-y) y = 0 := by rw [e,H.mul,H.symm y u,yu,star_zero,mul_zero]
  have ne : x ≠ y := by
    intro eq
    rw [← e,eq,sub_self,zero_left] at l
    exact (by norm_num : (-1/2 : ℚ) ≠ 0) ((ι).injective (l.symm.trans (map_zero _).symm))
  have xx : H.h x x = ι (1/2) := by
    rw [e] at orth
    unfold x
    rw [H.add,H.add_right,H.add_right,H.mul_right,yu,zero_mul,add_zero,orth,zero_add,yy,l]
    rw [← map_one (ι),← map_add]
    norm_num
  refine ⟨x,y,xx,yy,⟨x,Submodule.subset_span (Set.mem_singleton x),y,
    Submodule.subset_span (Set.mem_singleton y),ne,orth,1/2,-1/2,xx,by norm_num,
    by rw [e,l],by norm_num⟩,?_⟩
  intro z nz zx zy
  have t : H.h z (x-y) = 0 := by rw [H.sub_right,zx,zy,sub_zero]
  rw [e,H.mul_right] at t
  exact sig.2.2.1 z nz ((mul_eq_zero.mp t).resolve_right (by simpa using hb))

end
end ACSP.Hermitian.Form
