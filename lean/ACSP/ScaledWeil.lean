import ACSP.WeilIntegralBall

/-!
# Square classes and the factor of two

The rank calculation uses the character of a shear B given by
ψ(c xᵀ B x). The normalized Schrödinger representation uses the
character t ↦ ψ(2ct). This accounts for the half in its central law.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section
variable {k P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    {ψ : P → kˣ} {O : Subring P}

structure Base (O : Subring P) (ψ : P → kˣ) : Prop where
  add : ∀ a b, ψ (a+b) = ψ a * ψ b
  integral : Integral O
  trivial : ∀ z ∈ O, ψ z = 1
  detect : ∀ a, (∀ b ∈ O, ψ (a*b) = 1) → a ∈ O
  half : (2:P)⁻¹ ∈ O

namespace Base
variable (D : Base O ψ)

def char (a : P) : Multiplicative P →* kˣ where
  toFun t := ψ (a * t.toAdd)
  map_one' := by rw [toAdd_one,mul_zero,D.trivial _ O.zero_mem]
  map_mul' s t := by rw [toAdd_mul,mul_add,D.add]

omit [CharZero P] in
theorem dual : SelfDual O (D.char 1) where
  integral a h := by simpa [char] using D.trivial a h
  detect a h := D.detect a (fun b hb => by simpa [char] using h b hb)

omit [CharZero P] in
theorem lc (a : P) : IsLocallyConstant (fun t : P => D.char a (.ofAdd t)) := by
  have h : IsLocallyConstant ψ := by simpa [char] using D.integral.constant D.dual
  exact h.comp_continuous (continuous_const.mul continuous_id)

omit [CharZero P] in
theorem nt {a : P} (ha : a ≠ 0) : ∃ t, D.char a (.ofAdd t) ≠ 1 := by
  obtain ⟨t,h⟩ := D.integral.nontrivial D.dual
  exact ⟨t/a,by simpa [char,mul_div_cancel₀ _ ha] using h⟩

variable [ProperSpace P] [CharP k 2] (I : Type) [Fintype I] [DecidableEq I]

def ball := (D.integral.exists_ball k I).choose

omit [DecidableEq I] [CharZero P] [CharP k 2] in
theorem indicator : Ball O (D.ball I) := (D.integral.exists_ball k I).choose_spec

omit [DecidableEq I] [CharP k 2] in
theorem datum : Datum O (D.lc 1) (D.ball I) :=
  ⟨D.nt one_ne_zero,D.dual,D.half,D.indicator I⟩

variable {I} (i : I) (c : Pˣ)

def twice (c : Pˣ) : Pˣ := Units.mk0 (2*c.val) (mul_ne_zero two_ne_zero c.ne_zero)

def action := ((D.datum I).weil i).comp (change (twice c)).toMonoidHom

theorem covariance : Covariant (D.lc (2*c.val)) (D.action i c) := by
  apply ((D.datum I).covariance i).rescale (twice c)
  intro x
  change ψ _ = ψ (1 * (2*c.val*x))
  rw [one_mul,toAdd_ofAdd]

theorem smooth (f : Test k I P) : IsLocallyConstant (fun g => D.action i c g f) :=
  ((D.datum I).smooth i f).comp_continuous (continuous_change (twice c))

theorem shear (B : Matrix I I P) (h : B.IsSymm) (f : Test k I P) (x : I → P) :
    (D.action i c (upper B h) f).val x =
      (ψ (c.val * (x ⬝ᵥ B *ᵥ x)) : k) * f.val x := by
  rw [(D.covariance i c).shear_formula (D.nt (mul_ne_zero two_ne_zero c.ne_zero))
    (D.indicator I).one (D.indicator I).reflect]
  have eq : 2 * c.val * ((B *ᵥ x) ⬝ᵥ x / 2) = c.val * (x ⬝ᵥ B *ᵥ x) := by
    rw [dotProduct_comm (B *ᵥ x)]
    ring
  exact congrArg (fun t => (ψ t : k) * f.val x) eq

theorem levi (A : GL I P) (f : Test k I P) (x : I → P) :
    (D.action i c (Sp.levi A) f).val x = f.val (A.valᵀ *ᵥ x) :=
  (D.covariance i c).levi_formula (D.nt (mul_ne_zero two_ne_zero c.ne_zero))
    (D.indicator I).one (D.indicator I).reflect A f x

end Base
end
end ACSP.Sp.Parameter
