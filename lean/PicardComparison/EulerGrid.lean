import ACSP.AmpleEulerHomogeneity

/-! # Extending an Euler identity from large positive powers to all integers -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech
open PicardSystem Euler Polynomial
noncomputable section
set_option maxHeartbeats 1500000

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)

theorem euler_integers (amp : HasAmple X) (a b : A) :
    ∃ p : Polynomial ℝ, ∀ m : ℤ, p.eval (m:ℝ) = (chi P (m • a + b) : ℝ) := by
  obtain ⟨p,hp⟩ := euler_line (P := P) amp a b
  refine ⟨p, fun m => ?_⟩
  obtain ⟨q,hq⟩ := euler_line (P := P) amp a (m • a + b)
  have e : q = taylor (m:ℝ) p := by
    apply agree_large m.natAbs
    intro n hn
    have non : 0 ≤ (n:ℤ)+m := by omega
    obtain ⟨r,hr⟩ := Int.eq_ofNat_of_zero_le non
    rw [hq,taylor_eval,← Int.cast_natCast (R := ℝ),← Int.cast_add,hr,Int.cast_natCast,hp]
    rw [← add_assoc,← natCast_zsmul a n,← add_smul,hr,natCast_zsmul]
  have t := hq 0
  simpa only [e,taylor_eval,Nat.cast_zero,zero_add,zero_smul] using t

omit [CharP k 2] [IsAlgClosed k] [GrpObj X] [GrpObj Y] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left] in
private theorem extend_axis {f g : ℤ → ℤ} {p q : Polynomial ℝ} (c : ℤ)
    (hp : ∀ m : ℤ, p.eval (m:ℝ) = (f m:ℝ))
    (hq : ∀ m : ℤ, q.eval (m:ℝ) = (g m:ℝ))
    {d : ℕ} (h : ∀ m : ℕ, d ≤ m → f m = g m * c) : ∀ m : ℤ, f m = g m * c := by
  have eq : p = q * C (c:ℝ) := by
    apply agree_large d
    intro n hn
    rw [← Int.cast_natCast,hp,h n hn,eval_mul,hq,eval_C,Int.cast_mul]
  intro m
  have e := hp m
  rw [eq,eval_mul,hq,eval_C,← Int.cast_mul] at e
  exact Int.cast_injective (α := ℝ) e.symm

theorem extend_product (amp : HasAmple X) (amp' : HasAmple Y)
    (a : A) (u v : B) {d : ℕ}
    (large : ∀ n m : ℕ, d ≤ n → d ≤ m →
      chi Q (n • u + m • v) = chi P (n • a) * chi P (m • a)) (n m : ℤ) :
    chi Q (n • u + m • v) = chi P (n • a) * chi P (m • a) := by
  obtain ⟨p,hp⟩ := euler_integers P amp a 0
  simp only [add_zero] at hp
  have row (j : ℕ) (hj : d ≤ j) : chi Q (n • u + j • v) = chi P (n • a) * chi P (j • a) := by
    obtain ⟨q,hq⟩ := euler_integers Q amp' u (j • v)
    exact extend_axis (chi P (j • a)) hq hp (d := d)
      (fun i hi => by simpa using large i j hi hj) n
  obtain ⟨q,hq⟩ := euler_integers Q amp' v (n • u)
  rw [add_comm,mul_comm]
  exact extend_axis (chi P (n • a)) hq hp (d := d)
    (fun j hj => by rw [add_comm,mul_comm]; simpa using row j hj) m

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.extend_product
