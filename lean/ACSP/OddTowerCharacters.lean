import ACSP.OddTowerRows

/-! # All smooth characters of the Siegel group are trace characters -/
namespace ACSP.Sp.PlaneTest
open Matrix Frequency Filter Topology
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {P k G : Type*} [Field P] [NeZero (2 : P)] [Field k] [Group G]
    {ψ : P → kˣ}

theorem sum_rows (B : Matrix I I P) (sym : B.IsSymm) :
    (∑ i, ∑ j, testRow i j (B i j / 2)) = B := by
  have half (i j : I) : B i j / 2 + B i j / 2 = B i j := by field_simp; ring
  simp only [testRow,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => single j i (B i j / 2))]
  have rev (j i : I) : single i j (B j i / 2) = single i j (B i j / 2) := by
    rw [sym.apply i j]
  simp only [rev,Matrix.sum_sum_single]
  ext i j
  exact half i j

variable (A : Pairing I G ψ)

theorem ext_rows (onto : ∀ g, ∃ B : Matrix I I P, B.IsSymm ∧ A.shear B = g)
    (mul : ∀ B C : Matrix I I P, B.IsSymm → C.IsSymm → A.shear (B+C) = A.shear B * A.shear C)
    {χ ξ : G →* kˣ}
    (eq : ∀ i j a, χ (A.shear (testRow i j a)) = ξ (A.shear (testRow i j a))) : χ = ξ := by
  let good := fun B : Matrix I I P => B.IsSymm ∧ χ (A.shear B) = ξ (A.shear B)
  have zero : good 0 := by
    have h := mul 0 0 (by rfl) (by rfl)
    rw [zero_add] at h
    have e := (mul_left_cancel ((mul_one _).trans h)).symm
    exact ⟨rfl,by rw [e,map_one,map_one]⟩
  have sums (f : I → Matrix I I P) (hf : ∀ i, good (f i)) : good (∑ i, f i) := by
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
    (onto : ∀ g, ∃ B : Matrix I I P, B.IsSymm ∧ A.shear B = g)
    (mul : ∀ B C : Matrix I I P, B.IsSymm → C.IsSymm → A.shear (B+C) = A.shear B * A.shear C)
    (cont : ∀ i j, Continuous (fun a => A.shear (testRow i j a)))
    (χ : G →* kˣ) (lc : IsLocallyConstant χ) :
    ∃ M : Matrix I I P, M.IsSymm ∧ χ = A.char M := by
  have coeff (i j : I) : ∃ c : P, ∀ a, χ (A.shear (testRow i j a)) = ψ (c*a) := by
    apply Duality.represent O ψ _ smooth add (lc.comp_continuous (cont i j)) _ conductor ht lim
    intro a b
    have e : testRow i j (a+b) = testRow i j a + testRow i j b := by
      unfold testRow
      rw [single_add,single_add]
      abel
    simp only [Function.comp_apply,e,mul _ _ (row_symmetric _ _ _) (row_symmetric _ _ _),map_mul]
  choose c hc using coeff
  have cs (i j : I) : c i j = c j i := by
    apply Shear.pair_separates add nt
    intro a
    rw [mul_comm a,mul_comm a,← hc,← hc,testRow,testRow,add_comm]
  let M : Matrix I I P := of (fun i j => c i j / 2)
  have sym : M.IsSymm := by
    ext i j
    exact congrArg (fun u : P => u / 2) (cs j i)
  refine ⟨M,sym,ext_rows A onto mul (fun i j a => ?_)⟩
  rw [hc,A.formula _ _ (row_symmetric _ _ _),row_trace sym]
  change ψ (c i j * a) = ψ (a * (2 * (c i j / 2)))
  rw [mul_div_cancel₀ _ (NeZero.ne (2 : P)),mul_comm]

end ACSP.Sp.PlaneTest

namespace ACSP.Sp.PlaneTest
open Matrix Filter Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P k : Type*} [Field P] [Field k]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)

def pairing (add : ∀ a b, ψ (a+b) = ψ a * ψ b) : Pairing I (N I P) ψ where
  shear B := by classical exact if h : B.IsSymm then n B h else 1
  char := traceChar add
  formula := by
    intro M B h
    rw [dite_eq_left h]
    rfl

theorem shear_eq (B : Matrix I I P) (h : B.IsSymm) : (pairing (I := I) add).shear B = n B h := by
  simp [pairing,h]

theorem onto : ∀ g, ∃ B : Matrix I I P, B.IsSymm ∧ (pairing (I := I) add).shear B = g := by
  intro g
  obtain ⟨B,h,rfl⟩ := param g
  exact ⟨B,h,shear_eq add B h⟩

variable [TopologicalSpace P] [IsTopologicalRing P]

theorem continuous_row (i j : I) :
    Continuous (fun a => (pairing (I := I) add).shear (testRow i j a)) := by
  simp_rw [fun a => shear_eq add _ (row_symmetric i j a)]
  apply continuous_n
  have e : (testRow i j : P → Matrix I I P) = (fun a : P => a • testRow i j 1) := by
    funext a
    simp [testRow,smul_add,Matrix.smul_single]
  rw [e]
  fun_prop

variable [NeZero (2 : P)]

theorem all_characters (O : Subring P) [CompactSpace O]
    (smooth : IsLocallyConstant ψ) (nt : ∃ y, ψ y ≠ 1)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {t : P} (ht : t ≠ 0) (lim : Tendsto (fun m : ℕ => t^m) atTop (𝓝 0))
    (χ : N I P →* kˣ) (lc : IsLocallyConstant χ) :
    ∃ M : Matrix I I P, M.IsSymm ∧ χ = traceChar add M := by
  apply matrix_character (pairing (I := I) add) O smooth add nt conductor ht lim (onto add) _
    (continuous_row add) χ lc
  intro B C hB hC
  rw [shear_eq add _ (hB.add hC),shear_eq add _ hB,shear_eq add _ hC,n_add]


end
end ACSP.Sp.PlaneTest
