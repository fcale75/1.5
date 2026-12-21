import ACSP.NormPrime

/-! # The quaternion norm equation with integral parameters over the rationals -/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section
namespace Descent
variable {p : ℕ} {a b c : ℤ}

theorem Small.prev (h : Small (p+1) a) : Small p a ∨ (0 < p ∧ a = p) := by
  unfold Small at *
  omega

theorem repeat_entry {x : ℚ} (h : Represents x (-1) p) (hp : 0 < p) :
    Represents x p p := by
  have nz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  simpa using (h.exchange nz).mul (Represents.neg_right x p)

theorem Good.largest (ih : Good p) (hp : 0 < p) (ha : Small (p+1) a) (hb : Small (p+1) b) :
    Represents a b p := by
  have twice (x : ℤ) (hx : Small p x) : Represents x p p := by
    apply repeat_entry _ hp
    simpa using ih.positive hp hx (b := -1) (.inl rfl)
  rcases ha.prev with sa|⟨_,rfl⟩ <;> rcases hb.prev with sb|⟨_,rfl⟩
  · exact ih.positive hp sa sb
  · simpa using twice a sa
  · simpa using (twice b sb).flip
  simp only [Int.cast_natCast]
  apply repeat_entry _ hp
  simpa using (twice (-1) (.inl rfl)).flip

theorem Good.step (ih : Good p) : Good (p+1) := by
  intro a b c ha hb hc pos
  have nz (h : 0 < p) : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  rcases hc.prev with sc|⟨hp,rfl⟩
  · rcases hb.prev with sb|⟨hp,rfl⟩
    · rcases ha.prev with sa|⟨hp,rfl⟩
      · exact ih _ _ _ sa sb sc pos
      simpa using ((ih.largest hp hb hc).exchange (nz hp)).flip
    simpa using (ih.largest hp ha hc).exchange (nz hp)
  simpa using ih.largest hp ha hb

theorem good : ∀ p : ℕ, Good p := by
  intro p
  induction p with
  | zero =>
    intro a b c ha hb hc h
    unfold Small at ha hb hc
    omega
  | succ p ih => exact ih.step

theorem positive_third (ha : a = -1 ∨ 0 < a) (hb : b = -1 ∨ 0 < b) (hc : 0 < c) :
    Represents a b c := by
  let p := (a+b+c+4).toNat
  apply good p a b c _ _ _ (.inr (.inr hc)) <;> unfold Small p <;> omega

end Descent

theorem Represents.mul_right {a b c d : ℚ} (h : Represents a b c) (k : Represents a d c)
    (nb : b ≠ 0) (nd : d ≠ 0) (nc : c ≠ 0) : Represents a (b*d) c :=
  ((h.exchange nc).mul (k.exchange nc)).exchange (mul_ne_zero nb nd)

theorem integer_norm {a b c : ℤ} (ha : a < 0) (hb : b < 0) (hc : 0 < c) :
    Represents a b c := by
  have nz : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have first (x : ℤ) (hx : x = -1 ∨ 0 < x) : Represents x a c := by
    have h := Descent.positive_third hx (b := -1) (.inl rfl) hc
    have k := Descent.positive_third hx (b := -a) (.inr (by omega)) hc
    simpa using h.mul_right k (by norm_num) (by exact_mod_cast neg_ne_zero.mpr ha.ne) nz
  have h := (first (-1) (.inl rfl)).flip
  have k := (first (-b) (.inr (by omega))).flip
  simpa using h.mul_right k (by norm_num) (by exact_mod_cast neg_ne_zero.mpr hb.ne) nz

end
end ACSP.Hermitian.QuaternionModel
