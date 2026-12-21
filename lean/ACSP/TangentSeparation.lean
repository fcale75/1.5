import ACSP.ThetaBaseChange
import ACSP.ThetaKernelExponent

/-! # Detecting a subalgebra by tangent vectors

If a functional annihilates a subalgebra of a finite local algebra,
multiplication by elements of its maximal ideal reduces the order of
the functional. Thus the obstruction can be detected in order one.
-/
namespace ACSP.Inversion.Cartier
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- A tangent vector at the point p, expressed as a linear functional. -/
def Tangent (p : R →ₐ[k] k) (f : R →ₗ[k] k) : Prop :=
  f 1 = 0 ∧ ∀ x y, p x = 0 → p y = 0 → f (x*y) = 0

theorem Tangent.leibniz {p : R →ₐ[k] k} {f : R →ₗ[k] k} (h : Tangent p f) (x y : R) :
    f (x*y) = p x * f y + p y * f x := by
  have e := h.2 (x - p x • (1:R)) (y - p y • (1:R)) (by simp) (by simp)
  rw [sub_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    one_mul,one_mul,mul_one,map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,
    h.1,smul_zero,smul_zero,sub_zero,smul_eq_mul,smul_eq_mul] at e
  exact sub_eq_zero.mp e |> fun t => by rw [← sub_eq_iff_eq_add.mp t]

theorem tangent_separates (p : R →ₐ[k] k) (I : Ideal R) (res : ∀ x, p x = 0 ↔ x ∈ I)
    (S : Submodule k R) (one : (1:R) ∈ S)
    (mul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (sep : ∀ f : R →ₗ[k] k, Tangent p f → (∀ x ∈ S, f x = 0) → f = 0)
    (n : ℕ) (f : R →ₗ[k] k) (van : ∀ x ∈ S, f x = 0)
    (high : ∀ x ∈ I, ∀ y ∈ I^(n+1), f (x*y) = 0) : f = 0 := by
  induction n generalizing f with
  | zero =>
    exact sep f ⟨van _ one,fun x y hx hy =>
      high x ((res x).mp hx) y (by rw [zero_add,pow_one]; exact (res y).mp hy)⟩ van
  | succ n ih =>
    have dec (x : R) (hx : x ∈ I) (y : R) (hy : y ∈ I) (z : R) (hz : z ∈ I^(n+1)) :
        f (x*(y*z)) = 0 :=
      high x hx _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hy hz)
    have stab (s : R) (hs : s ∈ S) (hi : s ∈ I) (x : R) : f (s*x) = 0 := by
      have e := ih (f.comp (LinearMap.mul k R s)) (fun y hy => van _ (mul s hs y hy))
        (fun y hy z hz => dec s hi y hy z hz)
      exact DFunLike.congr_fun e x
    apply sep f _ van
    refine ⟨van _ one,?_⟩
    intro x y hx hy
    let g := f.comp (LinearMap.mul k R x) - f x • p.toLinearMap
    have ev (z : R) : g z = f (x*z) - f x * p z := rfl
    have e : g = 0 := by
      apply ih
      · intro s hs
        have eq := stab (s - p s • (1:R)) (S.sub_mem hs (S.smul_mem _ one))
          ((res _).mp (by simp)) x
        rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,mul_comm s,
          mul_comm (p s)] at eq
        exact eq
      intro u hu z hz
      rw [ev,dec x ((res x).mp hx) u hu z hz,map_mul,(res _).mpr hu,zero_mul,mul_zero,sub_zero]
    have eq := ev y
    rw [e,LinearMap.zero_apply,hy,mul_zero,sub_zero] at eq
    exact eq.symm

end
end ACSP.Inversion.Cartier
