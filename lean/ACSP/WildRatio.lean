import ACSP.UnitGenerator
import ACSP.Duality

/-!
# The exact order of the residual ratio on one principal unit

At an absolute degree-one prime the nontrivial additive character
has prime order on every nonzero argument. Evaluate the ratio on
a power of the reciprocity image of 1+p. The lifting-the-exponent
calculation gives its exact order at every depth.
-/
namespace ACSP.TwoLines
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k] {p : ℕ} [Fact p.Prime]
    {ψ : F → kˣ}

omit [Fintype F] in
theorem character_power (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (n : ℕ) (x : F) : ψ (n • x) = ψ x ^ n := by
  induction n with
  | zero => rw [zero_smul,Duality.zero add,pow_zero]
  | succ n ih => rw [succ_nsmul,add,ih,pow_succ]

theorem character_order (card : Fintype.card F = p)
    (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (nt : ∃ y, ψ y ≠ 1)
    {x : F} (nx : x ≠ 0) : orderOf (ψ x) = p := by
  have pow : p • x = 0 := by
    rw [← card,← Nat.card_eq_fintype_card]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  have ord := addOrderOf_eq_prime pow nx
  let f : Fin p → F := fun i => i.val • x
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x := x) (ord.symm ▸ i.isLt)
      (ord.symm ▸ j.isLt) eq)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by rw [Fintype.card_fin,card]⟩
  apply orderOf_eq_prime
  · rw [← character_power add,pow,Duality.zero add]
  intro h
  obtain ⟨y,hy⟩ := nt
  obtain ⟨i,rfl⟩ := bij.2 y
  exact hy (by unfold f; rw [character_power add,h,one_pow])

def OnUnits (p n : ℕ) (ψ : F → kˣ) (a b : F) (x : kˣ) : Prop :=
  ∀ d u : ℕ, (1+p)^d = 1+p^(n+1)*u → x^d = ψ (u • a) / ψ (u • b)

theorem ratio_order (card : Fintype.card F = p) (odd : Odd p)
    (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (nt : ∃ y, ψ y ≠ 1)
    {n : ℕ} {a b : F} (ne : a ≠ b) {x : kˣ} (units : OnUnits p n ψ a b x) :
    orderOf x = p^(n+1) := by
  obtain ⟨u,nu,eq⟩ := unit_generator odd n
  have ratio : x^(p^n) = ψ (a-b)^u := by
    rw [units _ u eq,← character_power add,nsmul_sub]
    apply mul_right_cancel (b := ψ (u • b))
    rw [div_mul_cancel,← add,sub_add_cancel]
  have ord := character_order card add nt (sub_ne_zero.mpr ne)
  apply order_from_power
  · rw [ratio,Ne,← orderOf_dvd_iff_pow_eq_one,ord]
    exact nu
  rw [ratio,← pow_mul,mul_comm,pow_mul,← ord,pow_orderOf_eq_one,one_pow]

end
end ACSP.TwoLines
