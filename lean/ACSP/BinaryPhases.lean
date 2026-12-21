import ACSP.TransportCoefficients
import ACSP.BallSelection

/-!
# The two phases in the product

Conjugating the upper unipotents by the local matrix multiplies the
first coordinate of the shear by its determinant, after one fixed
change of coordinates in SL₂. Frobenius contributes the factor Q.
-/
namespace ACSP.Balls
open Sp.Line Axis ClassSet
noncomputable section
variable {P k T : Type} [Field P] [Field k] [Group T] [TopologicalSpace P]
    {ψ : P → kˣ} {i : SL P →* T} {c a : P}

theorem phase_nat (d : Sp.CharacterData ψ) (x : P) (Q : ℕ) :
    ψ ((Q:P)*x) = ψ x ^ Q := by
  induction Q with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    apply mul_left_cancel (a := ψ 0)
    rw [← d.add,add_zero,mul_one]
  | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,d.add,ih,pow_succ]

theorem phase_inj (d : Sp.CharacterData ψ) {x y : P}
    (h : ∀ r, (ψ (r*x) : k) = ψ (r*y)) : x = y := by
  by_contra ne
  obtain ⟨z,hz⟩ := d.nt
  let r := z / (x-y)
  have eq : r*x = z+r*y := by
    rw [← sub_eq_iff_eq_add,← mul_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
  have e : ψ (r*x) = ψ (r*y) := Units.ext (h r)
  rw [eq,d.add] at e
  exact hz (mul_right_cancel (e.trans (one_mul _).symm))

structure Phase (ψ : P → kˣ) (c : P) (R : SL P → P → k) : Prop where
  cp : ∀ g, IsCompact (Function.support (R g))
  upper : ∀ r g x, R (n r*g) x = (ψ (r*(c*x^2)) : k) * R g x

variable {R S : SL P → P → k}

theorem Phase.twist (d : Sp.CharacterData ψ) (H : Phase ψ c R) (p : SL P → SL P)
    (u : SL P) (adj : ∀ r g, u * p (n r*g) = n (a*r) * (u*p g))
    (Q : ℕ) (α : k ≃+* k) (coeff : ∀ x, α x = x^Q) :
    Phase ψ (c*(Q:P)*a) (fun g x => α (R (u*p g) x)) := by
  constructor
  · intro g
    have e : Function.support (fun x => α (R (u*p g) x)) =
        Function.support (R (u*p g)) := by
      ext x
      simp [Function.mem_support]
    rw [e]
    exact H.cp _
  · intro r g x
    rw [adj,H.upper,map_mul,coeff,← Units.val_pow_eq_pow_val,← phase_nat d]
    congr 3
    ring

variable [IsTopologicalRing P]

theorem binary_values (d : Sp.CharacterData ψ) (h : Phase ψ c R) (j : Phase ψ (c*a) S)
    {b : T → k} (hb : Coeff i (fun g (z : P × P) => R g z.1 * S g z.2) b)
    (L : (T → k) →ₗ[k] k) {l : P}
    (eq : ∀ r g, L (right k (i (n r * g)) b) = (ψ (r*l) : k) * L (right k (i g) b))
    {g : SL P} (nz : L (right k (i g) b) ≠ 0) :
    ∃ x y : P, l = c * (x^2 + a*y^2) := by
  let q := fun z : P × P => c * (z.1^2 + a*z.2^2)
  let m := fun r (z : P × P) => (ψ (r*q z) : k)
  have lc (r) : IsLocallyConstant (m r) := by
    have ct : Continuous (fun z => r*q z) := by unfold q; fun_prop
    exact (d.lc.comp_continuous ct).comp Units.val
  have act (r : P) (g : SL P) :
      (fun z : P × P => R (n r*g) z.1 * S (n r*g) z.2) =
        m r * (fun z : P × P => R g z.1 * S g z.2) := by
    funext z
    simp only [h.upper,j.upper,Pi.mul_apply,m]
    rw [show r*q z = r*(c*z.1^2) + r*(c*a*z.2^2) by unfold q; ring,d.add,Units.val_mul]
    ring
  obtain ⟨z,_,hz⟩ := hb.detect n m _ lc act L eq nz ((h.cp g).prod (j.cp g))
    (fun _ hx => ⟨left_ne_zero_of_mul hx,right_ne_zero_of_mul hx⟩)
  exact ⟨z.1,z.2,(phase_inj d hz).symm⟩

end
end ACSP.Balls
