import ACSP.HurwitzPointMassFormula

/-! # Writing a sign orbit as one or two point masses -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


omit [Fintype F] in
theorem orbit_mass [DecidableEq F] (two : (2 : F) ≠ 0) (a : k) (x : ℕ → Space F)
    (z : x 0 = 0) (n d : ℕ) (pos : 0 < d)
    (dist : ∀ i < n, x i = 0 → i = 0) (i : ℕ) (hi : i < n*d) :
    (orbitBits a x d i).val =
      a^(i%d) • (if i < d then massAt (x (i/d))
        else massAt (x (i/d)) + massAt (-x (i/d))) := by
  split
  · rename_i lt
    funext y
    simp [orbitBits,massAt,Nat.div_eq_of_lt lt,z,mul_ite]
  rename_i ge
  have neq : x (i/d) ≠ -x (i/d) := by
    intro eq
    have zero : (2 : F) • x (i/d) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp eq
    have h := dist _ ((Nat.div_lt_iff_lt_mul pos).mpr hi) ((smul_eq_zero.mp zero).resolve_left two)
    exact ge ((Nat.div_eq_zero_iff_lt pos).mp h)
  funext y
  by_cases hy : y = x (i/d)
  · simp [orbitBits,massAt,hy,neq]
  simp [orbitBits,massAt,hy,mul_ite]

omit [Fintype F] [CharP k 2] in
theorem power_site_ext {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (rank : finrank k (Y F k) = n)
    (a : k) (x : ℕ → Space F) (z : x 0 = 0)
    (b : ℕ → Y F k) (h : PowerSites a x b n d)
    (u v : Y F k) (eq : ∀ j < n, u.val (x j) = v.val (x j)) : u = v := by
  obtain ⟨_,c,_,hc⟩ := basis_from_sites hn hd rank a x z b h
  have ev (l : Fin n) : c.coord l = evaluateAt (x l.val) := by
    apply c.ext
    intro j
    rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,← hc]
    change _ = (b _).val _
    rw [h _ l.isLt _ (Nat.mul_lt_mul_of_pos_right j.isLt hd),Nat.mul_div_cancel _ hd,
      Nat.mul_mod_left,pow_zero]
    simp [Fin.ext_iff]
  exact site_ext c x ev u v (fun l => eq l.val l.isLt)

omit [Fintype F] [CharP k 2] in
theorem same_sites {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (rank : finrank k (Y F k) = n)
    (a : k) (x : ℕ → Space F) (z : x 0 = 0)
    (b b' : ℕ → Y F k) (h : PowerSites a x b n d) (h' : PowerSites a x b' n d)
    (i : ℕ) (hi : i < n*d) : b i = b' i :=
  power_site_ext hn hd rank a x z b h _ _
    (fun l hl => (h l hl i hi).trans (h' l hl i hi).symm)

end
end ACSP.Hurwitz.FiniteModel
