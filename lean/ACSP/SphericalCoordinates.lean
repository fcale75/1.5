import ACSP.ScaledWeil

/-!
# Integral fixed vectors in the local Weil model

Upper shears force support on the integral ball. Modulation by
vectors in c⁻¹O is then trivial. The integral Weyl element
converts this into translation invariance by the same vectors.
Thus a nonzero fixed vector requires a unit parameter and is a
scalar multiple of the integral ball.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section
variable {k P I : Type} [NontriviallyNormedField P] [CharZero P] [Field k]
    [ProperSpace P] [CharP k 2] [Fintype I] [DecidableEq I]
    {O : Subring P} {ψ : P → kˣ} (A : Base O ψ)

section
variable {V : Type} [AddCommGroup V] [Module k V]

def Spherical (O : Subring P) (ρ : GroupSp I P →* V ≃ₗ[k] V) (x : V) :=
  ∀ g : GroupSp I P, (∀ i j, g.val i j ∈ O) → ρ g x = x

end

namespace Base
variable {A} {i : I} {c : Pˣ} {f : Test k I P}
    (norm : ∀ z : P, c.val*z^2 ∈ O ↔ z ∈ O)
    (fix : Spherical O (A.action i c) f)

include norm fix in
theorem supported (x : I → P) (hx : f.val x ≠ 0) (j : I) : x j ∈ O := by
  apply (norm _).mp
  apply A.detect
  intro b hb
  let B := Matrix.single j j b
  have h : B.IsSymm := by simp [B,Matrix.IsSymm]
  have mem (l m) : B l m ∈ O := by
    simp only [B,Matrix.single_apply]
    split
    · exact hb
    exact O.zero_mem
  have e := fix (upper B h) (by
    rintro (l|l) (m|m)
    · change (1 : Matrix I I P) l m ∈ O
      simp [Matrix.one_apply]; split <;> simp
    · exact mem l m
    · exact O.zero_mem
    change (1 : Matrix I I P) l m ∈ O
    simp [Matrix.one_apply]; split <;> simp)
  have d : c.val * (x ⬝ᵥ B *ᵥ x) = c.val * x j ^ 2 * b := by
    unfold B
    rw [Matrix.single_mulVec]
    change c.val * (x ⬝ᵥ Pi.single j (b*x j)) = _
    rw [dotProduct_single]
    ring
  have p := A.shear i c B h f x
  rw [e,d] at p
  exact Units.ext (mul_right_cancel₀ hx (p.symm.trans (one_mul _).symm))

include norm fix in
theorem modulated (v : I → P) (hv : ∀ j, c.val * v j ∈ O) :
    op (A.lc (2*c.val)) (Sum.elim v 0) f = f := by
  apply Subtype.ext
  funext x
  rw [op,apply_pair,smul_zero,sub_zero,zero_add]
  change (ψ (2*c.val * (v ⬝ᵥ x)) : k) * f.val x = f.val x
  by_cases h : f.val x = 0
  · rw [h,mul_zero]
  have mem : c.val * (v ⬝ᵥ x) ∈ O := by
    rw [dotProduct,Finset.mul_sum]
    exact O.sum_mem fun j _ => by rw [← mul_assoc]; exact O.mul_mem (hv j) (supported norm fix x h j)
  rw [mul_assoc,A.trivial _ (O.mul_mem (by norm_num) mem),Units.val_one,one_mul]

include norm fix in
theorem period (v : I → P) (hv : ∀ j, c.val * v j ∈ O) (x : I → P) :
    f.val (x-v) = f.val x := by
  have w := fix (swap I 1) (by
    rw [swap_matrix one_ne_zero]
    rintro (l|l) (m|m) <;> simp [Matrix.one_apply] <;> split <;> simp)
  have e : act (swap I (1:P)) (Sum.elim v 0) = Sum.elim (0 : I → P) v := by
    rw [act,swap_matrix one_ne_zero]
    simp [fromBlocks_mulVec]
  have p := congrArg (A.action i c (swap I 1)) (modulated norm fix v hv)
  rw [op,← LinearEquiv.mul_apply,A.covariance,e,LinearEquiv.mul_apply,w] at p
  have q := congrArg (fun g : Test k I P => g.val x) p
  simpa [apply_pair] using q

include norm fix in
theorem spherical_vector (ne : f ≠ 0) :
    c.val ∈ O ∧ (c⁻¹).val ∈ O ∧ f = f.val 0 • A.ball I := by
  have mem : c.val ∈ O := by simpa using (norm 1).mpr O.one_mem
  have eq : f = f.val 0 • A.ball I := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
    by_cases h : ∀ j, x j ∈ O
    · have e := period norm fix x (fun j => O.mul_mem mem (h j)) x
      rw [sub_self] at e
      rw [(A.indicator I).1 x h,mul_one,e]
    rw [(A.indicator I).2 x h,mul_zero]
    exact not_ne_iff.mp fun p => h (supported norm fix x p)
  have nz : f.val 0 ≠ 0 := fun h => ne (eq.trans (by rw [h,zero_smul]))
  let v : I → P := fun _ => (c⁻¹).val
  have e := period norm fix v (fun _ => by change c.val * (c⁻¹).val ∈ O; rw [Units.mul_inv]; exact O.one_mem) v
  rw [sub_self] at e
  exact ⟨mem,supported norm fix v (e ▸ nz) i,eq⟩

end Base
end
end ACSP.Sp.Parameter
