import ACSP.HurwitzFirstLevels

/-!
# The Levi subgroup fixes the point mass

Only the shear and partial Fourier formulas are used. The Levi
normalizes the shears, so the translate is supported at zero.
Evaluation at zero on the even model determines the scalar.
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


variable (C : CentralQuotient F G) (D : Formulas F k)

omit [CharP k 2] in
include C in
theorem diagonal (i : Fin 3) (a : F) :
    ∃ (B : M₃) (h : B.IsSymm), ∀ f x,
      D.Ω (upper B h) f x = (D.ψ (a * (x i)^2) : k) * f x := by
  have symm : (single i i a + single i i a).IsSymm := by
    rw [IsSymm,transpose_add,transpose_single]
  refine ⟨_,symm,fun f x => ?_⟩
  rw [D.shear,orbit_entry C.two,sq]

omit [CharP k 2] in
include C in
theorem shear_support (u : Functions F k)
    (fix : ∀ B : M₃, ∀ h : B.IsSymm, D.Ω (upper B h) u = u)
    (x : Space F) (nx : x ≠ 0) : u x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  change x i ≠ 0 at hi
  obtain ⟨a,ha⟩ := D.nt
  obtain ⟨B,h,e⟩ := diagonal C D i (a / (x i)^2)
  have eq := e u x
  rw [fix,div_mul_cancel₀ _ (pow_ne_zero _ hi)] at eq
  by_contra ne
  exact ha (Units.ext (mul_right_cancel₀ ne (eq.symm.trans (one_mul _).symm)))

include C in
theorem levi_mass (A : GL (Fin 3) F) : D.Ω (levi A) (delta F k) = delta F k := by
  have fix (B : M₃) (h : B.IsSymm) :
      D.Ω (upper B h) (D.Ω (levi A) (delta F k)) = D.Ω (levi A) (delta F k) := by
    apply (D.Ω (levi A⁻¹)).injective
    rw [← LinearEquiv.mul_apply,← map_mul,levi_shear,map_mul,LinearEquiv.mul_apply,
      ← LinearEquiv.mul_apply (D.Ω (levi A⁻¹)),← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
    exact D.fixes_mass _ _
  funext x
  by_cases h : x = 0
  · subst x
    exact D.origin C.odd C.two _ _ delta_even
  rw [shear_support C D _ fix x h]
  simp [delta,h]

include C in
theorem lifted_sign (c : Fˣ) (hc : c^2 = -1) (L : Lift D.Ω) :
    L.u negation ∈ S F k := by
  let g := dilation c
  have fix : D.Ω g (delta F k) = delta F k := levi_mass C D _
  have ev : symmetrize F k (L.u g) = 0 := by
    funext x
    exact (L.image g x).trans (by rw [fix,sub_self]; rfl)
  rw [← dilation_square c hc,sq]
  change L.u (g*g) ∈ S F k
  constructor
  · rw [L.at_zero,D.origin C.odd C.two g _ ev,CharTwo.add_self_eq_zero]
  intro x
  have e := L.image (g*g) x
  rw [map_mul,LinearEquiv.mul_apply,fix,fix,sub_self] at e
  exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)


end
end ACSP.Hurwitz.FiniteModel
