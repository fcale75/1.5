import ACSP.CurveOrderRosati
import ACSP.DihedralThetaCharacters

/-! # Theorem C using only the endomorphism ring in Deuring's theorem

Voight, Quaternion Algebras, Corollary 42.2.21. The order is prescribed
as a ring. The compatibility with the polarization is proved separately.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory MonObj
open Hermitian Hermitian.QuaternionModel Hermitian.Orders
open Inversion Inversion.ProjectivePair.Cech NumberField IsDedekindDomain
noncomputable section
variable {r : ℕ} [Fact r.Prime] {k : Type} [Field k] [CharP k r] [IsAlgClosed k]

def realizesOrders (r : ℕ) [Fact r.Prime] [CharP k r] (d : AbelianInvariants k) : Prop :=
  ∀ {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D] (B : QuaternionModel ℚ D),
    B.definite → (∀ v : HeightOneSpectrum (𝓞 ℚ), B.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal) →
    ∀ S : StarSubalgebra ℤ D, MaximalOrder S.toSubalgebra →
    ∃ (E : Over (Spec (CommRingCat.of k))) (_ : GrpObj E) (_ : IsCommMonObj E)
      (_ : IsProper E.hom) (_ : AlgebraicGeometry.IsIntegral E.left)
      (_ : GeometricallyIntegral E.hom), d.dim E = 1 ∧ Nonempty (CurveOrderMap S E)

theorem realizesOrders.deuring {d : AbelianInvariants k} (curves : realizesOrders r d)
    (law : AbelianLaws d) (pic : picardVarieties k) (origin : ellipticOrigin d) :
    Deuring r d := by
  intro D _ _ _ B hd ram S maximal
  obtain ⟨E,g,comm,pr,integ,geom,dim,⟨u⟩⟩ := curves B hd ram S maximal
  exact CurveOrderMap.ordered B S maximal.1 r u law dim pic origin

theorem RationalInputs.from_endomorphism_rings (d : AbelianInvariants k)
    (central : TheoremB.arithmeticC ℚ) (surface : TheoremB.spectralInputs ℚ)
    (transfer : TheoremB.oddPlaceInputs ℚ) (mp : TheoremB.allPlacesC ℚ)
    (laws : AbelianLaws d) (univ : poincareExistence k) (perfect : thetaCharacters k)
    (origin : ellipticOrigin d) (curves : realizesOrders r d) : RationalInputs r k d :=
  RationalInputs.from_theta_characters d central surface transfer mp laws univ perfect
    (curves.deuring laws (LineHom.picardGroupFunctor.varieties univ) origin)

end
end ACSP.Arithmetic.Dihedral
