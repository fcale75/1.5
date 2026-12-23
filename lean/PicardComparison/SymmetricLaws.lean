import SymmetricChoice
import ACSP.AmpleInputs

/-! # It suffices to know I.1 for symmetric polarizations

The index theorem still concerns arbitrary L. Only its auxiliary ample
direction H is taken symmetric and globally generated. -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] {A : Type} [AddCommGroup A]
    {P : PicardSystem X.left A} {S : PicardProducts X}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

open Inversion.Index

structure SymmetricRR (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  rr : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A)
    (S : PicardProducts X) (D : DualVariety P S) (a : A),
    ample (P.rep a) → P.pullClass P (inverseMap X) a = a →
      Euler.chi P a ^ 2 = (degree (D.polar a).left : ℤ)

structure SymmetricIndex (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  index : ∀ {A : Type} [AddCommGroup A] (P : PicardSystem X.left A) (h : A),
    ample (P.rep h) → P.pullClass P (inverseMap X) h = h → generated P h →
    ∀ a : A, ∀ p : Polynomial ℝ,
    (∀ n : ℕ, p.eval (n:ℝ) = (Euler.chi P (n • h + a) : ℝ)) →
    p.eval 0 ≠ 0 → ∀ i : ℕ, i ≠ positiveRoots p → Subsingleton (sheafCohomology (P.rep a) i)

structure SymmetricLaws (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
    [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : Prop where
  indexLaw : SymmetricIndex X
  rrLaw : SymmetricRR X

theorem polar_fixed_add (a b : A)
    (fixed : ∀ t : pt ⟶ X, P.pullClass P (rightTranslate t).left b = b) :
    D.polar (a+b) = D.polar a := by
  apply proper_ext
  intro t
  apply D.cl_injective
  rw [D.polar_eval,D.polar_eval,map_add,fixed]
  abel

theorem SymmetricRR.ample (r : SymmetricRR X) : ampleRR D := by
  intro a amp
  obtain ⟨b,f,sym,am⟩ := symmetric_choice D a
  have eq := r.rr P S D _ (am amp) sym
  rw [polar_fixed_add D a b f,add_comm a,chi_fixed D ⟨_,amp⟩ a b f] at eq
  exact eq

theorem SymmetricIndex.unrestricted (r : SymmetricIndex X)
    (P : PicardSystem X.left A) (h : A) (amp : ample (P.rep h)) (a : A)
    (p : Polynomial ℝ) (hp : ∀ n : ℕ, p.eval (n:ℝ) = (Euler.chi P (n • h + a) : ℝ))
    (nz : p.eval 0 ≠ 0) (i : ℕ) (ne : i ≠ positiveRoots p) :
    Subsingleton (sheafCohomology (P.rep a) i) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := PrimeProduct.commutes X 2
  obtain ⟨B,_,Q,⟨S⟩⟩ := LineHom.picardGroupFunctor.varieties (poincare_proved k) X
  obtain ⟨D⟩ := PicardDual.hasDual_proved P S
  obtain ⟨b,f,sym,am⟩ := symmetric_choice D h
  obtain ⟨m,hm,gen,_⟩ := generate_twist P (h+b) 0 (am amp)
  let H := m • (h+b)
  obtain ⟨q,hq⟩ := euler_line (P := P) ⟨_,amp⟩ H a
  have same (t : ℕ) : p.eval ((m*t:ℕ):ℝ) = q.eval ((1*t:ℕ):ℝ) := by
    rw [hp,Nat.one_mul,hq,show H = m • (h+b) from rfl,← mul_smul,Nat.mul_comm t m,nsmul_add]
    rw [show (m*t) • h + (m*t) • b + a = (m*t) • b + ((m*t) • h + a) by abel]
    rw [chi_fixed D ⟨_,amp⟩ _ ((m*t) • b) (fun x => by rw [map_nsmul,f])]
  have z : p.eval 0 = q.eval 0 := by simpa using same 0
  rw [equal_dilations hm (by decide) same] at ne
  exact r.index P H (ample_power P _ (am amp) m hm)
    (by unfold H; rw [map_nsmul,sym]) gen a q hq (z ▸ nz) i ne

theorem SymmetricLaws.ample (r : SymmetricLaws X) : AmpleLaws X where
  index P := r.indexLaw.unrestricted P
  rr _ _ D := r.rrLaw.ample D

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.SymmetricLaws.ample
