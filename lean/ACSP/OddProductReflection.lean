import ACSP.OddChartRestriction
import ACSP.OddReflectionSlices
import ACSP.CechReflectionProduct
import ACSP.OddFixedClasses
import ACSP.OddAffineInitial

/-! # The complementary reflection preserves products and fixes their first factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 1600000
variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} {v : Y.left ⟶ Y.left} (E : Atlas Y.left v w)
    (ac : affineAcyclic L) [CharP k 2]

open ACSP.Arithmetic.HamiltonSplit Scheme.Modules BundleChain
variable {S p split kill E} {B : BasisAtZero Y.hom N E}
    {D₁ : LocalFunctions.FirstBundle k P}
    (C : S.ChartProduct p split kill E (D₁.functions.value D₁.M) B)
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] [IsCommMonObj X] [IsMonHom i]

variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (ex : identityPoint X (IsLocalRing.closedPoint k) = o)
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zero : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (van : ∀ j, affineAcyclic (bundle L j))

namespace ChartProduct

variable {A : OriginData D L} [IsAlgClosed k] (e : AddMonoid.End G)
    (proj : ∀ z, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))
    (idem : ∀ z, e (e z) = e z)
    (fixed : ∀ x, e (inc₁ x) = inc₁ x)
    (onto : ∀ z, ∃ x, inc₁ x = e z)
    (a : X ⟶ X) (act : ∀ z, u (.ofAdd z) ≫ a = u (.ofAdd ((e z + e z) - z)))
    (F : A.FixedLift a.left)
    (ρ : Limit D L van →ₗ[k] Limit D L van)
    (compat : ∀ x, ρ ((A.tower van).project x) =
      (A.tower van).project (F.action free van x))

include zero ey proj idem fixed onto act compat in
theorem stable (z : firstCohomology Y.hom E N) :
    ∃ w : firstCohomology Y.hom E N, ∀ y,
      ρ (inc D L van 1 (fromBase D L van 1
        (product p D E (affine_initial van) (C.multiply y) z))) =
      inc D L van 1 (fromBase D L van 1
        (product p D E (affine_initial van) (C.multiply y) w)) := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  have ha := reflection_twice u e idem a act
  have reflect := inverts_factor u i p split e idem proj a act
  let H := S.factorLift D E ey free (C.no_sections free zero) (identityPoint_fixed Y)
    reflect F (inverseMap_over Y) inverse_times
  obtain ⟨l,hl,hl'⟩ := F.on_base free van ρ compat ha (affine_initial van)
  obtain ⟨b,_⟩ := OriginData.initial_bundle (D := E) N (S.levels 1)
  let j := transportIso b (H.iso 1)
  have hj := transport_twice b (H.iso 1) (inverseMap_twice Y) (H.twice S.line (inverseMap_twice Y) 1)
  refine ⟨pullFirstOver (inverseMap_over Y) E E S.affine (alongSection j) z,fun y => ?_⟩
  rw [hl']
  apply congrArg (inc D L van 1)
  apply congrArg (fromBase D L van 1)
  exact reflection_product free S.line (fun x => (sliceAt u inc₁ i x).left) S.iso
    (slice_cover u inc₁ i p e proj onto) (identityPoint_over Y) ha (inverseMap_twice Y)
    (reflection_slice u inc₁ i p e proj split idem fixed a act) (inverseMap_over Y)
    (reflection_project u i p e proj split idem a act) (slice_section u inc₁ i p split kill)
    (alongSection l) j hl hj (C.multiply y) D E F.over (Over.w p) (affine_initial van) S.affine z

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
