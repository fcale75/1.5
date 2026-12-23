import ACSP.HurwitzFiniteDilation

/-! # One of the two chosen finite Weil actions detects the vector -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]
variable {p : ℕ} [Fact p.Prime]

variable (D E : Formulas (ZMod p) k) (s : ZMod p) (hs : s ≠ 0)
    (rel : ∀ b, E.ψ (s^2*b) = D.ψ b)
    (odd : Odd (Fintype.card (ZMod p))) (two : (2:ZMod p) ≠ 0)

variable {V : Type} [AddCommGroup V] [Module k V]
    (C : CentralQuotient (ZMod p) G) (ρ : G →* V ≃ₗ[k] V)

include hs rel in
theorem dilate_coordinate {x : V} (h : Coordinate C E ρ x) :
    Coordinate C D ρ x := by
  obtain ⟨b,e,n⟩ := h
  refine ⟨(dilate s).comp b,?_,?_⟩
  · intro g v
    rw [LinearMap.comp_apply,e,dilate_equivariant D E s hs rel C.odd C.two]
    rfl
  exact (map_ne_zero_iff _ (dilate_injective s hs)).mpr n

theorem classify_coordinate [PerfectRing k 2] (classes : TwoClasses p) {x : V}
    (h : Coordinate C E ρ x) : Coordinate C D ρ x ∨ Coordinate C (other D) ρ x := by
  obtain ⟨u,hu,h₁|h₂⟩ := character_class classes D E
  · exact Or.inl (dilate_coordinate D E u hu h₁ C ρ h)
  exact Or.inr (dilate_coordinate (other D) E u hu h₂ C ρ h)

end
end ACSP.Hurwitz.FiniteModel
