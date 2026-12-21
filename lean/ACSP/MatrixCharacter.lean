import ACSP.Duality
import ACSP.Fiber
import Mathlib.Data.Matrix.Basis

/-!
# Parametrization of all smooth shear characters by symmetric matrices

Restrict a smooth character to each one-parameter subgroup supported on
a row and column. Scalar duality gives its coefficient. The trace has a
factor of two on these subgroups, including the diagonal.
-/
namespace ACSP.Shear
open Matrix Frequency Filter Topology
open scoped Matrix

variable {P k G : Type*} [Field P] [NeZero (2 : P)] [Field k] [Group G]
    {ψ : P → kˣ}

theorem sum_rows (B : Mat P) (sym : B.IsSymm) :
    (∑ i, ∑ j, row i j (B i j / 2)) = B := by
  have half (i j : Fin 3) : B i j / 2 + B i j / 2 = B i j := by field_simp; ring
  simp only [row,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => single j i (B i j / 2))]
  have rev (j i : Fin 3) : single i j (B j i / 2) = single i j (B i j / 2) := by
    rw [sym.apply i j]
  simp only [rev,Matrix.sum_sum_single]
  ext i j
  exact half i j

variable (A : Pairing G ψ)

theorem ext_rows (onto : ∀ g, ∃ B : Mat P, B.IsSymm ∧ A.shear B = g)
    (mul : ∀ B C : Mat P, B.IsSymm → C.IsSymm → A.shear (B+C) = A.shear B * A.shear C)
    {χ ξ : G →* kˣ}
    (eq : ∀ i j a, χ (A.shear (row i j a)) = ξ (A.shear (row i j a))) : χ = ξ := by
  let good := fun B : Mat P => B.IsSymm ∧ χ (A.shear B) = ξ (A.shear B)
  have zero : good 0 := by
    have h := mul 0 0 (by rfl) (by rfl)
    rw [zero_add] at h
    have e := (mul_left_cancel ((mul_one _).trans h)).symm
    exact ⟨rfl,by rw [e,map_one,map_one]⟩
  have sums (f : Fin 3 → Mat P) (hf : ∀ i, good (f i)) : good (∑ i, f i) := by
    apply Finset.sum_induction
    · intro B C hb hc
      exact ⟨hb.1.add hc.1,by rw [mul _ _ hb.1 hc.1,map_mul,map_mul,hb.2,hc.2]⟩
    · exact zero
    · exact fun i _ => hf i
  apply MonoidHom.ext
  intro g
  obtain ⟨B,sym,rfl⟩ := onto g
  have goodB : good B := by
    rw [← sum_rows B sym]
    exact sums _ (fun i => sums _ (fun j => ⟨row_symmetric _ _ _,eq _ _ _⟩))
  exact goodB.2

variable [TopologicalSpace P] [IsTopologicalRing P] [TopologicalSpace G]

theorem matrix_character (O : Subring P) [CompactSpace O]
    (smooth : IsLocallyConstant ψ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ y, ψ y ≠ 1)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {t : P} (ht : t ≠ 0) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0))
    (onto : ∀ g, ∃ B : Mat P, B.IsSymm ∧ A.shear B = g)
    (mul : ∀ B C : Mat P, B.IsSymm → C.IsSymm → A.shear (B+C) = A.shear B * A.shear C)
    (cont : ∀ i j, Continuous (fun a => A.shear (row i j a)))
    (χ : G →* kˣ) (lc : IsLocallyConstant χ) :
    ∃ M : Mat P, M.IsSymm ∧ χ = A.char M := by
  have coeff (i j : Fin 3) : ∃ c : P, ∀ a, χ (A.shear (row i j a)) = ψ (c*a) := by
    apply Duality.represent O ψ _ smooth add (lc.comp_continuous (cont i j)) _ conductor ht lim
    intro a b
    have e : row i j (a+b) = row i j a + row i j b := by
      unfold row
      rw [single_add,single_add]
      abel
    simp only [Function.comp_apply,e,mul _ _ (row_symmetric _ _ _) (row_symmetric _ _ _),map_mul]
  choose c hc using coeff
  have cs (i j : Fin 3) : c i j = c j i := by
    apply pair_separates add nt
    intro a
    rw [mul_comm a,mul_comm a,← hc,← hc,row,row,add_comm]
  let M : Mat P := of (fun i j => c i j / 2)
  have sym : M.IsSymm := by
    ext i j
    exact congrArg (fun u : P => u / 2) (cs j i)
  refine ⟨M,sym,ext_rows A onto mul (fun i j a => ?_)⟩
  rw [hc,A.formula _ _ (row_symmetric _ _ _),row_trace sym]
  change ψ (c i j * a) = ψ (a * (2 * (c i j / 2)))
  rw [mul_div_cancel₀ _ (NeZero.ne (2 : P)),mul_comm]

end ACSP.Shear
