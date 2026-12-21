import ACSP.CurveQuaternion
import Mathlib.Algebra.CharP.Basic

/-!
# No integer annihilates all the geometric points

Doubling replaces x by x⁴. Two different powers of doubling
therefore give distinct endomorphisms, since every x occurs.
If a nonzero integer annihilated the group, these powers would
all be indexed by its finitely many residue classes.
-/
namespace ACSP.Inversion.HamiltonCurve
open WeierstrassCurve Polynomial
open scoped Classical Quaternion
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
omit [IsAlgClosed k] in
theorem twice_x (x y : k) (h : (E k).toAffine.Nonsingular x y) :
    ∃ (z : k) (hz : (E k).toAffine.Nonsingular (x^4) z),
      (2:ℕ) • Affine.Point.some x y h = Affine.Point.some _ _ hz := by
  have ne : y ≠ (E k).toAffine.negY x y := by rw [Shift.negative]; grind
  have eq : (E k).toAffine.addX x x ((E k).toAffine.slope x x y y) = x^4 := by
    rw [Shift.tangent ne]
    simp only [Affine.addX,E,toAffine]
    grind
  rw [two_smul,Affine.Point.add_of_Y_ne ne]
  rw [← eq]
  exact ⟨_,_,rfl⟩

omit [IsAlgClosed k] in
theorem double_pow (x y : k) (h : (E k).toAffine.Nonsingular x y) (n : ℕ) :
    ∃ (z : k) (hz : (E k).toAffine.Nonsingular (x^(4^n)) z),
      (2^n:ℕ) • Affine.Point.some x y h = Affine.Point.some _ _ hz := by
  induction n with
  | zero => simpa using (show ∃ (z : k) (hz : (E k).toAffine.Nonsingular x z),
        Affine.Point.some x y h = Affine.Point.some _ _ hz from ⟨y,h,rfl⟩)
  | succ n ih =>
    obtain ⟨z,hz,e⟩ := ih
    rw [pow_succ' 2,mul_smul,e,pow_succ 4,pow_mul]
    exact twice_x _ _ hz

theorem all_x (x : k) : ∃ y, (E k).toAffine.Nonsingular x y := by
  let f : k[X] := X^2 + X - C (x^3)
  have deg : f.degree = 2 := by unfold f; compute_degree!
  obtain ⟨y,h⟩ := IsAlgClosed.exists_root f (by rw [deg]; norm_num)
  refine ⟨y,Affine.equation_iff_nonsingular.mp ((equation x y).mpr ?_)⟩
  simpa [IsRoot.def,f,sub_eq_zero] using h

theorem distinct_powers (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    Function.Injective (fun n : ℕ => ((2^n:ℕ) : AddMonoid.End (Points k))) := by
  intro n m h
  have e : (X : k[X])^(4^n) = X^(4^m) := by
    apply Polynomial.funext
    intro x
    obtain ⟨y,hy⟩ := all_x x
    obtain ⟨s,hs,hn⟩ := double_pow x y hy n
    obtain ⟨t,ht,hm⟩ := double_pow x y hy m
    have eq := DFunLike.congr_fun h (Affine.Point.some x y hy)
    simp only [AddMonoid.End.natCast_apply,hn,hm,Affine.Point.some.injEq] at eq
    simpa using eq.1
  have eq := congrArg Polynomial.natDegree e
  simp only [natDegree_X_pow] at eq
  exact (pow_right_strictMono₀ (by decide : (1:ℕ) < 4)).injective eq

theorem end_char_zero (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] :
    CharZero (AddMonoid.End (Points k)) := by
  let A := AddMonoid.End (Points k)
  apply (CharP.ringChar_zero_iff_CharZero _).mp
  by_contra h
  let p := ringChar A
  let f : ℕ → Fin p := fun n => ⟨2^n % p,Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩
  have inj : Function.Injective f := by
    intro n m e
    apply distinct_powers k
    have eq : 2^n % p = 2^m % p := congrArg Fin.val e
    exact (CharP.cast_eq_mod A p _).trans
      ((congrArg (Nat.cast : ℕ → A) eq).trans (CharP.cast_eq_mod A p _).symm)
  exact (Finite.of_injective f inj).false

end
end ACSP.Inversion.HamiltonCurve
