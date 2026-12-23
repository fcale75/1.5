import ACSP.KirillovDenominators

/-! # The Whittaker functional equation from the Kirillov model

Both normalized integrals of the same minimal vector are monomials.
The two translations have opposite signs. This proves the equation
on every translate, hence for every unit-invariant vector. -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Topology Filter
namespace Model
variable (M : Model τ p)

variable {M} {x y : Y} {l u : ℤ} {m : ℕ}

open Polynomial

theorem normalized_step {A : Polynomial ℂ} (unit : A.coeff 0 = 1)
    {f g r : ℤ → ℂ} {c : ℂ} {s : ℤ}
    (eq : ∀ i, r i = f i + c * g (i+s)) (i : ℤ) :
    normalized A r i = normalized A f i + c * normalized A g (i+s) := by
  simp only [← convolve_normal unit,funext eq,convolve_linear]

theorem minimal.functional (h : M.minimal y m) (sm : Smooth τ)
    {A B : Polynomial ℂ} (ua : A.coeff 0 = 1) (ub : B.coeff 0 = 1)
    (d : ∀ i : ℤ, normalized A (M.direct y) i = if i = 0 then 1 else 0)
    (e : ∀ i : ℤ, normalized B (M.dual y) i =
      M.dual y (-(m:ℤ)) * (if i = -(m:ℤ) then 1 else 0))
    (x : Y) (r : radial τ x) (i : ℤ) :
    normalized B (M.dual x) i =
      M.dual y (-(m:ℤ)) * normalized A (M.direct x) (-(m:ℤ)-i) := by
  obtain ⟨l,lo⟩ := M.direct_bound sm x
  obtain ⟨b,hi⟩ := M.dual_bound sm x
  have hx : M.bounds x l (-b) := ⟨r,lo,by rwa [neg_neg]⟩
  apply h.induction hx
  · simp [normalized,dual,direct]
  intro z hz n _ _ c
  have a (j : ℤ) : M.direct (z+c • move τ p n y) j =
      M.direct z j + c * M.direct y (j + -n) := M.direct_step z y c n j
  rw [normalized_step ua a,normalized_step ub (M.dual_step z y c n),
    hz,d,e,show -(m:ℤ)-i + -n = -(m:ℤ)-(i+n) by omega]
  simp only [sub_eq_zero,eq_comm (a := i+n) (b := -(m:ℤ))]
  ring

variable [IsUltrametricDist P] [ProperSpace P] [Nontrivial Y]

theorem minimal.zeta (h : M.minimal y m) (sm : Smooth τ) : M.zeta m := by
  obtain ⟨A,ua,d⟩ := h.direct_euler sm
  obtain ⟨B,ub,e⟩ := h.dual_euler sm
  exact ⟨A,B,Units.mk0 _ h.dual_ne,ua,ub,⟨y,h.1.1,d⟩,h.functional sm ua ub d e⟩

theorem zeta_exists (M : Model τ p) (sm : Smooth τ) : ∃ m, M.zeta m := by
  obtain ⟨m,y,h⟩ := M.minimal_exists sm
  exact ⟨m,h.zeta sm⟩

end Model
end
end ACSP.ClassSet.Kirillov
