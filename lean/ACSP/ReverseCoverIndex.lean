import ACSP.CompareCoverIndex
import ACSP.ReverseAmple

/-! # Index on the quotient without descent of ampleness -/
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

def EtaleInputs.descent [IsCommMonObj X] {I R : Type} [Fintype I] [DecidableEq I]
    [Ring R] {incl : Matrix I I ℤ →+* R}
    (laws : EtaleInputs k) (P : PicardSystem X.left A) (Q : PicardSystem Y.left B)
    (S : PicardProducts X) (M : PowerRR incl A)
    (dim : numericalDimension X = Fintype.card I)
    (amp : ample (P.rep M.principal))
    (sym : P.pullClass P (inverseMap X) M.principal = M.principal)
    (finite : ∀ n : ℕ, 0 < n → IsFinite ((𝟙 X)^n : X ⟶ X).left)
    (chi : ∀ a, M.χ a = coherentEuler X.hom (numericalDimension X) (P.rep a)) :
    CoherentIndex X Y M P Q where
  finite := (laws.index Y).finite
  characteristic a := by rw [chi,dim]
  polynomial a := by
    rw [← dim]
    exact (laws.index X).polynomial P M.principal amp a
  degree f := degree f.left
  positive f fin et sur := degree_pos f.left
  scale f fin et sur b := by
    have eq : numericalDimension X = numericalDimension Y := congrArg
      (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
    rw [← dim,laws.scale_class P Q f fin et sur,eq]
  index f fin et sur c e b p eval nz i ne := by
    obtain ⟨m,hm,hc⟩ := e
    obtain ⟨a,n,hn,hamp,ha⟩ := reverse_ample P Q S M.principal amp sym finite f
    have eq : numericalDimension X = numericalDimension Y := congrArg
      (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
    rw [← dim,eq] at eval
    exact laws.compare_index P Q f fin et sur _ a n hn hamp ha c m hm hc b p eval nz i ne

end
end ACSP.Polarization
