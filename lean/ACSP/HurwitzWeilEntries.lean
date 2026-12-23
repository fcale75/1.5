import ACSP.HurwitzOrbitMass

/-! # Entries of the first twisted matrix on sign orbits -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words Presentation Machine
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D : Formulas F k) {t : k} (root : t^2+t+1 = 0)
local notation "q₀" => Fintype.card F
local notation "d₀" => Formula.degree (Fintype.card F)
variable [DecidableEq F]

def massEntry (g : J₃) (s : k) (a y : Space F) : k :=
  ∑ b : Space F,
    let (c,e) := outputPair g a b
    if c = y then s * (D.ψ (((e ⬝ᵥ c) - (b ⬝ᵥ a))/2) : k) else 0

theorem mass_entry (g : J₃) (s : k) (a y : Space F) (two : (2 : F) ≠ 0)
    (odd : Odd (Fintype.card F)) :
    s * D.Ω g (massAt a) y = massEntry D g s a y := by
  rw [point_mass_formula D odd two,Finset.sum_apply,Finset.mul_sum,massEntry]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (outputPair g a b).1 = y
  · simp [massAt,h]
  simp [massAt,h,Ne.symm h]

omit [N.Normal] in
theorem twisted_orbit_entry (w : Gen) (g : J₃) (lift : R.p (PresentedGroup.of w) = C.π g)
    (a : k) (x : ℕ → Space F) (z : x 0 = 0) (n d : ℕ) (pos : 0 < d)
    (dist : ∀ i < n, x i = 0 → i = 0) (i : ℕ) (hi : i < n*d) (y : Space F) :
    ((R.coefficients (evenAction C D) (character t root)).ρ (PresentedGroup.of w)
      (orbitBits a x d i) : Y F k).val y =
      let s := t*a^(i%d)
      let v := x (i/d)
      if i < d then massEntry D g s v y
      else massEntry D g s v y + massEntry D g s (-v) y := by
  change t^(cubic (PresentedGroup.of w)).toAdd.val *
    (evenAction C D (R.p (PresentedGroup.of w)) (orbitBits a x d i)).val y = _
  rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one,lift,even_apply,
    orbit_mass C.two a x z n d pos dist i hi,map_smul,Pi.smul_apply,smul_eq_mul,← mul_assoc]
  dsimp only
  split
  · exact mass_entry D g _ _ _ C.two C.odd
  rw [map_add,Pi.add_apply,mul_add,mass_entry D g _ _ _ C.two C.odd,
    mass_entry D g _ _ _ C.two C.odd]

end
end ACSP.Hurwitz.FiniteModel
