import ACSP.HurwitzWeilEntries

/-! # The numerical test for the two matrices, entry by entry -/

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

omit [Fintype F] [CharP k 2] [DecidableEq F] in
theorem unpack_site {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (rank : finrank k (Y F k) = n)
    (a : k) (x : ℕ → Space F) (z : x 0 = 0) (b : ℕ → Y F k)
    (site : PowerSites a x b n d) (m l : ℕ) (hl : l < n) :
    (unpackBits b (n*d) m).val (x l) = readDigit a d (digitAt d m l) := by
  change evaluateAt (x l) (unpackBits b (n*d) m) = _
  have hb := (basis_from_sites hn hd rank a x z b site).1
  rw [unpack_blocks a b hb,map_sum,Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hl)]
  · rw [map_smul]
    change _ • (b _).val _ = _
    rw [site _ hl _ (Nat.mul_lt_mul_of_pos_right hl hd),Nat.mul_div_cancel _ hd,
      Nat.mul_mod_left,pow_zero,ite_eq_left rfl,smul_eq_mul,mul_one]
  intro j hj ne
  rw [map_smul]
  change _ • (b _).val _ = _
  rw [site _ hl _ (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hj) hd),
    Nat.mul_div_cancel _ hd,ite_eq_right ne,smul_zero]

omit [N.Normal] in
theorem columns_of_entries {p n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (rank : finrank k (Y F k) = n) (a : k) (x : ℕ → Space F) (z : x 0 = 0)
    (labels : ∀ i < n, ∀ j < n, (x j = x i ∨ x j = -x i) ↔ i = j)
    (b : ℕ → Y F k) (site : PowerSites a x b n d)
    (g : Gen → J₃) (lift : ∀ w, R.p (PresentedGroup.of w) = C.π (g w))
    (entries : ∀ w, ∀ i < n*d, ∀ j < n,
      let s := t*a^(i%d)
      let v := x (i/d)
      (if i < d then massEntry D (g w) s v (x j)
        else massEntry D (g w) s v (x j) + massEntry D (g w) s (-v) (x j)) =
      readDigit a d (digitAt d (Formula.column p w i) j)) :
    ColumnIdentity (R.coefficients (evenAction C D) (character t root)) b (n*d)
      (Formula.column p) := by
  intro w i hi
  apply power_site_ext hn hd rank a x z b site
  intro j hj
  have eq := same_sites hn hd rank a x z b _ site (orbit_sites a x n d labels) i hi
  have dist (l : ℕ) (hl : l < n) (h : x l = 0) : l = 0 :=
    (labels l hl 0 hn).mp (.inl (z.trans h.symm))
  rw [eq,twisted_orbit_entry R C D root w (g w) (lift w) a x z n d hd dist i hi]
  exact (entries w i hi j hj).trans
    (unpack_site hn hd rank a x z b site (Formula.column p w i) j hj).symm

end
end ACSP.Hurwitz.FiniteModel
