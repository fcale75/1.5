import ACSP.FiniteReductionCompare
import ACSP.RationalActionCoordinates

/-! # Reduction of integer points using any finite set of affine coordinates -/
namespace ACSP.Arithmetic.Principal
open Levels CategoryTheory ProfiniteGrp.ProfiniteCompletion
noncomputable section

variable {G Γ Δ T S : Type} [Group G] [Group Γ] [Group Δ]

structure AffineCoordinates (i : Γ →* G) (A : Reductions Γ) (T : Type) where
  injective : Function.Injective i
  coords : G → T → ℚ
  values : Γ → T → ℤ
  agree : ∀ x, coords (i x) = rationalValues (values x)
  integral : ∀ g, (∀ a, ∃ z : ℤ, coords g a = z) → g ∈ i.range
  congruent : ∀ n x, x ∈ (A.level n).toSubgroup ↔
    ∀ a, (n.val : ℤ) ∣ values x a - values 1 a

variable {i : Γ →* G} {A : Reductions Γ} {j : Δ →* G} {B : Reductions Δ}

namespace AffineCoordinates
variable (X : AffineCoordinates i A T) (Y : AffineCoordinates j B S)

theorem refine [Fintype S] (h : expressedBy X.coords Y.coords) :
    ∀ n, ∃ m, ∀ x ∈ (A.level m).toSubgroup,
      ∃ y ∈ (B.level n).toSubgroup, i x = j y := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨d,hd⟩ := common_denominator P
  intro n
  refine ⟨d*n,?_⟩
  intro x hx
  have diff (a : S) : ∃ z : ℤ, Y.coords (i x) a - (Y.values 1 a : ℚ) =
      (n.val : ℚ) * z := by
    have one : Y.coords (i 1) a = (Y.values 1 a : ℚ) := by
      rw [map_one,← map_one j,Y.agree]
      rfl
    rw [← one,hP,hP,X.agree,X.agree]
    exact hd n _ _ ((X.congruent _ x).mp hx) a
  have mem : i x ∈ j.range := by
    apply Y.integral
    intro a
    obtain ⟨z,hz⟩ := diff a
    refine ⟨(n.val : ℤ)*z + Y.values 1 a,?_⟩
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,← hz,sub_add_cancel]
  obtain ⟨y,hy⟩ := mem
  refine ⟨y,(Y.congruent _ _).mpr ?_,hy.symm⟩
  intro a
  obtain ⟨z,hz⟩ := diff a
  rw [← hy,Y.agree,rationalValues] at hz
  exact ⟨z,by exact_mod_cast hz⟩

variable [Fintype S] [DecidableEq S] {D : Δ →* Module.End ℤ (S → ℤ)}

def matrix (L : IntegralModel j D) :
    AffineCoordinates j (Reductions.ofMatrix D) (Positions S) where
  injective := L.injective
  coords := L.coords
  values := entries D
  agree := L.agree
  integral := L.integral
  congruent := entries_test D

theorem kernel [Fintype T] (L : IntegralModel j D) (h : expressedBy X.coords L.coords)
    (k : expressedBy L.coords X.coords) :
    Nonempty (A.projection.ker ≃ₜ* (projection D).ker) :=
  Reductions.compare i j A D X.injective L.injective
    (X.refine (matrix L) h) ((matrix L).refine X k)

end AffineCoordinates
end
end ACSP.Arithmetic.Principal
