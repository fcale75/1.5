import ACSP.HurwitzSplitKernel

/-! # The projective level imposes one common sign on the whole matrix -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

open Sp Sp.Parameter FiniteModel
local notation "M₀" => Matrix (Fin 3) (Fin 3) order

def CongruentSign (p : ℕ) (g : Linear) : Prop :=
  (∀ i j, (p:order) ∣ (integralPart g - 1 : M₀) i j) ∨
  (∀ i j, (p:order) ∣ (integralPart g - (-1) : M₀) i j)

namespace Splitting
variable {p : ℕ} [Fact p.Prime] (S : Splitting (ZMod p))
    (images : Gen → GroupSp (Fin 3) (ZMod p))
    (red : ∀ w, S.six (generatorLift w) = (images w).val)
    {G : Type} [Group G] (C : CentralQuotient (ZMod p) G)

theorem projective_kernel (g : Linear) :
    S.onProjective images red C (project g) = 1 ↔ CongruentSign p g := by
  change C.π (S.onLinear images red g) = 1 ↔ _
  rw [C.ker,CongruentSign,← S.matrix_zero,← S.matrix_zero,
    map_sub,map_one,map_sub,map_neg,map_one,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro (h|h)
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr ((congrArg Subtype.val h).trans negation_val)
  rintro (h|h)
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext (h.trans negation_val.symm))

theorem actual_membership (g : Linear) :
    project g ∈ actualLevel z root (S.onProjective images red C) ↔
      (matrixAtTwo z root g).det = 1 ∧ CongruentSign p g := by
  change (deltaTwo z root (project g) = 1 ∧
    S.onProjective images red C (project g) = 1) ↔ _
  rw [delta_linear,projective_kernel]

end Splitting

end
end ACSP.Hurwitz.Arithmetic
