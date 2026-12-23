import ACSP.CurveAdjointMap
import ACSP.PrimePolarization

/-! # The Rosati involution for an elliptic curve with quaternionic endomorphisms

Riemann–Roch makes the degree of every relative polarization a square.
Thus the polarization is a scalar. This determines the adjoint.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Orders
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {d : AbelianInvariants k}
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

namespace CurveOrderMap
variable [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [GeometricallyIntegral E.hom] {A : Type} [AddCommGroup A]
    (P : PicardSystem E.left A) (T : PicardProducts E) (a : A)
    (sep : Function.Injective fun x => P.pullClass P (rightTranslate x).left a)
attribute [local instance] PicardProducts.c PicardProducts.a PrincipalRR.hom

variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (B : QuaternionModel ℚ D) (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
    (u : CurveOrderMap S E)
include B ord T sep in
theorem rosati (law : AbelianLaws d) (dim : d.dim E = 1)
    (pr : d.principal (X := E) (P.rep a)) (b : S) (x : pt ⟶ E) :
    P.pullClass P (u.endo b).left (changeAt P x a) =
      changeAt P (x ≫ u.endo (star b)) a := by
  obtain ⟨p,one,sq,rel⟩ := polar_map P T a sep u law pr
  obtain ⟨t,id,diag,adj⟩ := adjoint_map P T a sep u p rel
  have scalar (y : S) : star (t y * y) = t y * y := by
    obtain ⟨m,hm⟩ := scalar_polarizations B S ord (u.degree d) (u.degree_mul law)
      (u.degree_integer law dim) p one sq (P.pullClass P (u.endo y).left a)
    rw [diag,hm,star_intCast]
  rw [adj,adjoint_unique B S ord t id scalar]
end CurveOrderMap

/-- The origin divisor on a genus one group curve. It cuts out the
identity scheme-theoretically and gives a principal polarization. -/
def ellipticOrigin (d : AbelianInvariants k) : Prop :=
  ∀ (E : Over (Spec (CommRingCat.of k))) [GrpObj E] [IsCommMonObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left] [GeometricallyIntegral E.hom], d.dim E = 1 →
    ∀ {A : Type} [AddCommGroup A] (P : PicardSystem E.left A),
    ∃ (a : A) (s : Γ(P.rep a,⊤)),
      SectionDivisor.CutsOut (L := P.rep a) s (identityPoint E) ∧ d.principal (X := E) (P.rep a)

variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (B : QuaternionModel ℚ D) (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)

include B ord in
theorem CurveOrderMap.ordered (r : ℕ) [Fact r.Prime] [CharP k r] [IsAlgClosed k]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] [GeometricallyIntegral E.hom]
    (u : CurveOrderMap S E) (law : AbelianLaws d) (dim : d.dim E = 1)
    (pic : picardVarieties k) (origin : ellipticOrigin d) : Nonempty (OrderedCurve S d) := by
  obtain ⟨A,g,P,⟨T⟩⟩ := pic E
  obtain ⟨a,s,cut,pr⟩ := origin E dim P
  let := T.c
  have sep := principal_separates P T.double T.universal (law.prime_principalClosed r) a pr
  let := u.action
  exact ⟨{
    E := E
    one := dim
    endo := u.endo
    points := fun _ _ => rfl
    faith := u.faith
    full := u.full
    A := A
    P := P
    a := a
    s := s
    cut := cut
    principal := pr
    rosati := CurveOrderMap.rosati P T a sep B S ord u law dim pr }⟩

end
end ACSP.Arithmetic.Dihedral
