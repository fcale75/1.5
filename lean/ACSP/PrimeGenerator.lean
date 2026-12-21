import ACSP.ExceptionalUnits

/-!
# The quotient of a generator and its conjugate

At a prime above two the valuations of γ and its conjugate
are distinct. Consequently their images at a degree-one prime
cannot have a quotient of finite order. This gives a single
bound for the local characters after multiplying by all the
fixed residue unit orders.
-/
namespace ACSP.TwoLines
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

structure PrimeGenerator (p : ℕ) [Fact p.Prime] where
  E : Type
  [field : Field E]
  σ : E ≃+* E
  γ : Eˣ
  v : Eˣ →* Multiplicative ℤ
  distinct : v γ ≠ v (Units.map σ.toMonoidHom γ)
  emb : E →+* ℚ_[p]
  u : ℤ_[p]ˣ
  w : ℤ_[p]ˣ
  left : (u.val : ℚ_[p]) = emb γ.val
  right : (w.val : ℚ_[p]) = emb (σ γ.val)

attribute [instance] PrimeGenerator.field

namespace PrimeGenerator
variable (D : PrimeGenerator p)

theorem nontorsion {n : ℕ} (hn : 0 < n) : (D.u / D.w)^n ≠ 1 := by
  intro e
  rw [div_pow,div_eq_one] at e
  have eq := congrArg (fun z : ℤ_[p]ˣ => (z.val : ℚ_[p])) e
  simp only [Units.val_pow_eq_pow_val,PadicInt.coe_pow,D.left,D.right,← map_pow] at eq
  have global : D.γ^n = (Units.map D.σ.toMonoidHom D.γ)^n := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    rw [map_pow D.σ] at eq
    exact D.emb.injective eq
  have h := congrArg D.v global
  rw [map_pow,map_pow] at h
  have ha := congrArg Multiplicative.toAdd h
  rw [toAdd_pow,toAdd_pow,
    nsmul_eq_mul,nsmul_eq_mul] at ha
  exact D.distinct (Multiplicative.toAdd.injective
    (mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne') ha))

variable {k J : Type} [Field k] [Fintype J]

theorem bounded (odd : p ≠ 2) (E : J → Exceptional p) :
    ∃ N : ℕ, ∀ χ : ℤ_[p]ˣ →* kˣ, IsLocallyConstant χ →
      ∀ θ : ∀ i, (E i).U →* kˣ, (∀ i, IsLocallyConstant (θ i)) →
        χ D.u / χ D.w * (∏ i, θ i (E i).value) = 1 →
          ∀ z, orderOf (χ z) ≤ N := by
  let b := (D.u / D.w) ^ Exceptional.exponent E
  have nt : b^(p-1) ≠ 1 := by
    unfold b
    rw [← pow_mul]
    exact D.nontorsion (Nat.mul_pos (Exceptional.positive _) (Nat.sub_pos_of_lt hp.out.one_lt))
  obtain ⟨N,hN⟩ := LocalUnits.bound (k := k) p odd b nt
  refine ⟨N,fun χ lc θ sm eq => ?_⟩
  obtain ⟨c,cop,kill⟩ := Exceptional.total E θ sm
  apply hN χ lc c cop
  unfold b
  rw [map_pow,map_div,mul_eq_one_iff_eq_inv.mp eq,inv_pow,inv_pow,kill,inv_one]

end PrimeGenerator
end
end ACSP.TwoLines
