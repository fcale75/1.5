import ACSP.AmplePowerCohomology

namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index

omit [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] in
theorem AmpleLaws.compare_index (laws : AmpleLaws Y) (P : PicardSystem X.left A)
    (Q : PicardSystem Y.left B) (f : X ⟶ Y) (fin : IsFinite f.left) (et : Etale f.left)
    (sur : Surjective f.left) (scale : ∀ b : B,
      coherentEuler X.hom (numericalDimension X) (P.rep (Q.pullClass P f.left b)) =
      (degree f.left : ℤ) * coherentEuler Y.hom (numericalDimension Y) (Q.rep b))
    (h : A) (a : B) (n : ℕ) (hn : 0 < n) (amp : ample (Q.rep a))
    (ha : Q.pullClass P f.left a = n • h) (c : B) (m : ℕ) (hm : 0 < m)
    (hc : Q.pullClass P f.left c = m • h) (b : B) (p : Polynomial ℝ)
    (hp : ∀ t : ℕ, p.eval (t:ℝ) =
      (coherentEuler Y.hom (numericalDimension Y) (Q.rep (t • c + b)) : ℝ))
    (nz : p.eval 0 ≠ 0) (i : ℕ) (ne : i ≠ positiveRoots p) :
    Subsingleton (sheafCohomology (Q.rep b) i) := by
  obtain ⟨q,hq⟩ := Snapper.euler_line (P := Q) ⟨_,amp⟩ a b
  have same (t : ℕ) : p.eval ((n*t : ℕ) : ℝ) = q.eval ((m*t : ℕ) : ℝ) := by
    rw [hp,hq,Euler.chi]
    apply congrArg (Int.cast : ℤ → ℝ)
    have pos : (degree f.left : ℤ) ≠ 0 := by exact_mod_cast (degree_pos f.left).ne'
    apply mul_left_cancel₀ pos
    rw [← scale,← scale,
      map_add,map_add,map_nsmul,map_nsmul,hc,ha,smul_smul,smul_smul]
    rw [show n*t*m = m*t*n by ring]
  have e := same 0
  simp only [Nat.mul_zero,Nat.cast_zero] at e
  rw [equal_dilations hn hm same] at ne
  exact laws.index Q a amp b q hq (e ▸ nz) i ne

def AmpleOn.descent [IsCommMonObj X] {I R : Type} [Fintype I] [DecidableEq I]
    [Ring R] {incl : Matrix I I ℤ →+* R}
    (laws : AmpleOn X) (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    (univ : poincareExistence k) (S : PicardProducts X) (M : PowerRR incl A)
    (dim : numericalDimension X = Fintype.card I)
    (pr : (invariants k).principal (X := X) (P.rep M.principal))
    (sym : P.pullClass P (inverseMap X) M.principal = M.principal)
    (finite : ∀ n : ℕ, 0 < n → IsFinite ((𝟙 X)^n : X ⟶ X).left)
    (deg : Snapper.dilation X)
    (chi : ∀ a, M.χ a = coherentEuler X.hom (numericalDimension X) (P.rep a)) :
    HasAmple Y → CoherentIndex X Y M P Q := by
  intro hy
  have cx := laws.principal P M.principal pr deg
  have scale (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left] (b : B) :
      coherentEuler X.hom (numericalDimension X) (P.rep (Q.pullClass P f.left b)) =
      (degree f.left : ℤ) * coherentEuler Y.hom (numericalDimension Y) (Q.rep b) := by
    obtain ⟨D⟩ := laws.dual P S
    have := PrimeProduct.commutes Y 2
    obtain ⟨_,_,_,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties univ Y
    obtain ⟨E⟩ := laws.dual Q T
    have cy := laws.quotient D cx f _ pr sym finite hy
    exact D.etale_scale E cx cy _ pr sym finite f b
  exact {
    finite := Finiteness.line_finite Y hy.choose_spec
    characteristic a := by rw [chi,dim]
    polynomial a := by
      rw [← dim]
      exact cx.polynomial P M.principal pr.1 a
    degree f := degree f.left
    positive f fin et sur := degree_pos f.left
    scale f fin et sur b := by
      have eq : numericalDimension X = numericalDimension Y := congrArg
        (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
      rw [← dim,scale f,eq]
    index f fin et sur c e b p eval nz i ne := by
      obtain ⟨m,hm,hc⟩ := e
      obtain ⟨a,n,hn,hamp,ha⟩ := reverse_ample P Q S M.principal pr.1 sym finite f
      have eq : numericalDimension X = numericalDimension Y := congrArg
        (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
      rw [← dim,eq] at eval
      exact (laws.laws P S cx _ pr sym f hy).compare_index P Q f fin et sur (scale f)
        _ a n hn hamp ha c m hm hc b p eval nz i ne }

end
end ACSP.Polarization

