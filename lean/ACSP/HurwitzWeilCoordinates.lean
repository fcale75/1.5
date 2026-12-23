import ACSP.HurwitzFixedDifferences

/-!
# From linear Weil coordinates to projective even coordinates

The input is a family of trivial and full Weil coordinates with
fixed common kernel. Apply it to a nonfixed difference gx − x.
A trivial coordinate vanishes on this difference. The remaining
coordinate is even because the central sign acts trivially on V.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


variable {V : Type} [AddCommGroup V] [Module k V]
    (C : CentralQuotient F G) (D E : Formulas F k) (ρ : G →* V ≃ₗ[k] V)

def Coordinate (x : V) : Prop :=
  ∃ b : V →ₗ[k] Functions F k, (∀ g v, b (ρ (C.π g) v) = D.Ω g (b v)) ∧ b x ≠ 0

def Coordinates : Prop :=
  ∀ x : V, ¬ (∀ g, ρ g x = x) →
    (∃ l : Dual k V, (∀ g v, l (ρ g v) = l v) ∧ l x ≠ 0) ∨
      Coordinate C D ρ x ∨ Coordinate C E ρ x

theorem even_coordinate (x : V) (c : Coordinate C D ρ x) :
    ∃ b : V →ₗ[k] Y F k, (∀ g v, b (ρ g v) = evenAction C D g (b v)) ∧ b x ≠ 0 := by
  obtain ⟨b,h,n⟩ := c
  have image (v : V) : b v ∈ Y F k := by
    apply (even_iff _).mpr
    intro y
    have e := h negation v
    rw [(C.ker _).mpr (.inr rfl),map_one] at e
    exact (congrFun e y).trans (D.sign C.odd _ _)
  let f := b.codRestrict _ image
  refine ⟨f,?_,fun eq => n (congrArg (fun u : Y F k => u.val) eq)⟩
  intro g v
  obtain ⟨a,rfl⟩ := C.onto g
  apply Subtype.ext
  rw [even_apply]
  exact h a v

omit [CharP k 2] in
theorem on_difference (x : V) (g : G) (c : Coordinate C D ρ (ρ g x - x)) :
    Coordinate C D ρ x := by
  obtain ⟨b,h,n⟩ := c
  refine ⟨b,h,fun e => n ?_⟩
  obtain ⟨a,rfl⟩ := C.onto g
  rw [map_sub,h,e,map_zero,sub_zero]

theorem detect (maps : Coordinates C D E ρ) (x : V) (nx : ¬ ∀ g, ρ g x = x) :
    Coordinate C D ρ x ∨ Coordinate C E ρ x := by
  obtain ⟨g,hg⟩ := not_forall.mp (mt (fixed_of_differences C ρ x) nx)
  rcases maps _ hg with ⟨l,h,n⟩|a|b
  · exact (n (by rw [map_sub,h,sub_self])).elim
  · exact .inl (on_difference C D ρ x g a)
  exact .inr (on_difference C E ρ x g b)


end
end ACSP.Hurwitz.FiniteModel
