import CrossPull
import SymmetricLaws

/-! # A square identity without Riemann–Roch

An ample class with nonzero Euler characteristic gives a starting
point for polynomial continuation. This includes the case where the
class to be tested has Euler characteristic zero.
-/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
noncomputable section
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem (X ⊗ X).left B) (S : PicardProducts X)
local notation "x" => (CartesianMonoidalCategory.fst X X : X ⊗ X ⟶ X)
local notation "y" => (CartesianMonoidalCategory.snd X X : X ⊗ X ⟶ X)
attribute [local instance] PicardProducts.c PicardProducts.a

open Filter Polynomial
omit [IsCommMonObj X] in
theorem index_vanishing (cx : SymmetricIndex X) (a : A) (amp : ample (P.rep a))
    (hn : chi P a ≠ 0) : high_vanishing P a := by
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ a 0
  have nz : p ≠ 0 := by
    intro z
    have h := hp 1
    rw [z,eval_zero,one_smul,add_zero] at h
    exact hn (Int.cast_eq_zero.mp h.symm)
  filter_upwards [large_twist nz] with n en
  have t : (taylor (n:ℝ) p).eval 0 ≠ 0 := by
    rw [taylor_eval,zero_add]
    exact en.1
  rw [← en.2]
  apply cx.unrestricted P a amp _ _ _ t
  intro m
  rw [taylor_eval,← Nat.cast_add,hp,add_smul,add_zero]


omit [IsCommMonObj X] in
include S in
theorem chi_negative_sq (a : A) (am : ample (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a) (van : high_vanishing P a) :
    chi P (-a) ^ 2 = chi P a ^ 2 := by
  obtain ⟨d,hd⟩ := symmetric_monomial P S a am sym van
  obtain ⟨p,hp⟩ := euler_integers P ⟨_,am⟩ a 0
  have eq : p = C (chi P a : ℝ) * Polynomial.X ^ d := by
    apply agree_large 0
    intro n _
    rw [← Int.cast_natCast,hp,add_zero,natCast_zsmul,hd,eval_mul,eval_C,eval_pow,eval_X,
      Int.cast_mul,Int.cast_pow]
  have t := hp (-1)
  rw [eq,eval_mul,eval_C,eval_pow,eval_X,neg_smul,one_smul,add_zero,Int.cast_neg,Int.cast_one] at t
  have w : (chi P (-a) : ℝ)^2 = (chi P a : ℝ)^2 := by
    rw [← t,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  exact_mod_cast w

variable [GrpObj (X ⊗ X)] [IsProper (X ⊗ X).hom] [AlgebraicGeometry.IsIntegral (X ⊗ X).left]

include S in
theorem cross_nonzero (idx : SymmetricIndex X)
    (a : A) (am : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a)
    (nz : chi P a ≠ 0) : chi Q (crossClass P Q a)^2 = (chi P a ^ 2)^2 := by
  have van := index_vanishing P idx a am nz
  rw [chi_cross P Q S a am sym van,mul_pow,chi_negative_sq P S a am sym van,pow_two (chi P a ^ 2)]

include S in
theorem cross_square (idx : SymmetricIndex X)
    (h : A) (amp : ample (P.rep h)) (fixed : P.pullClass P (inverseMap X) h = h)
    (nz : chi P h ≠ 0)
    (a : A) (am : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a) :
    chi Q (crossClass P Q a)^2 = (chi P a ^ 2)^2 := by
  have linear (n : ℕ) (b c : A) :
      crossClass P Q (n • b + c) = n • crossClass P Q b + crossClass P Q c := by
    simp only [crossClass,map_add,map_nsmul,smul_sub]
    abel
  have extend (b c : A) (j : ℕ)
      (ev : ∀ᶠ n : ℕ in atTop, chi Q (crossClass P Q (n • b + c))^2 =
        (chi P (n • b + c) ^ 2)^2) :
      chi Q (crossClass P Q (j • b + c))^2 = (chi P (j • b + c) ^ 2)^2 := by
    obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ b c
    obtain ⟨q,hq⟩ := euler_line (P := Q) (ample_square P Q h amp) (crossClass P Q b) (crossClass P Q c)
    obtain ⟨m,hm⟩ := eventually_atTop.1 ev
    have eq : q^2 = (p^2)^2 := by
      apply agree_large m
      intro n hn
      rw [eval_pow,eval_pow,eval_pow,hq,hp,← linear]
      exact_mod_cast hm n hn
    have e := congrArg (fun r : Polynomial ℝ => r.eval (j:ℝ)) eq
    simp only [eval_pow,hq,hp,← linear] at e
    exact_mod_cast e
  obtain ⟨d,hd⟩ := symmetric_monomial P S h amp fixed (index_vanishing P idx h amp nz)
  suffices hh : chi Q (crossClass P Q (0 • h + a))^2 = (chi P (0 • h + a) ^ 2)^2 from by simpa using hh
  apply extend h a 0
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ a (m • h)
  have pn : p ≠ 0 := by
    intro z
    have e := hp 0
    rw [z,eval_zero,zero_smul,zero_add,hd] at e
    exact (mul_ne_zero nz (by positivity)) (Int.cast_eq_zero.mp e.symm)
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨t,ht⟩ := large_ample P a (m • h) am
  have line (n : ℕ) (hn : t ≤ n) (en : p.eval (n:ℝ) ≠ 0) :
      chi Q (crossClass P Q (n • a + m • h))^2 = (chi P (n • a + m • h) ^ 2)^2 := by
    rw [hp,Ne,Int.cast_eq_zero] at en
    exact cross_nonzero P Q S idx _ (ht n hn) (by rw [map_add,map_nsmul,map_nsmul,sym,fixed]) en
  have t' := extend a (m • h) 1 (by
    filter_upwards [eventually_ge_atTop t,large_twist pn] with n hn en
    exact line n hn en.1)
  rw [one_smul,add_comm] at t'
  exact t'

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.cross_square
