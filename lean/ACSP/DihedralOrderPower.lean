import ACSP.DihedralOrderedCurve

/-! # Passing from one elliptic curve to an arbitrary finite power -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {O : Type} [Ring O] [StarRing O] {d : AbelianInvariants k}
namespace OrderedCurve
variable (U : OrderedCurve O d)

include U in
theorem power_data (I : Type) [Fintype I]
    (pic : picardVarieties k) (cl : principalClosed d) :
    ∃ (Y : CurvePower k O I) (A : Type) (_ : AddCommGroup A)
      (P : PicardSystem Y.E.left A) (a : A),
      Nonempty (Y.OrderGeometry P a) ∧ d.dim Y.E = 1 ∧
      d.principal (X := Y.E) (P.rep a) ∧
      ∃ s : Γ(P.rep a,⊤), SectionDivisor.CutsOut (L := P.rep a) s (identityPoint Y.E) := by
  obtain ⟨X,g,proper,geom,p,mon,⟨limit⟩⟩ := geometric_powers U.E I
  let V := U.power p limit
  have := V.commutative
  obtain ⟨_,_,_,⟨S⟩⟩ := pic U.E
  obtain ⟨_,_,_,⟨T⟩⟩ := pic V.X
  let := S.c
  refine ⟨V,U.A,U.group,U.P,U.a,⟨?_⟩,U.one,U.principal,U.s,U.cut⟩
  exact {
    curve := S
    power := T
    geom := geom
    faith := U.faith
    full := U.full
    sep := principal_separates U.P S.double S.universal cl U.a U.principal
    rosati := U.rosati }

end OrderedCurve
end
end ACSP.Arithmetic.Dihedral
