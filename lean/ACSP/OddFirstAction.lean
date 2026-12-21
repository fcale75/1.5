import ACSP.OddProductComplete
import ACSP.OddReflectionZeros
import ACSP.OddNegatedSlices
import ACSP.OddFixedClasses
import ACSP.OddAffineInitial

/-! # Inversion on the first factor of an ordinary product -/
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
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

variable [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (ex : identityPoint X (IsLocalRing.closedPoint k) = o)
    (ey : identityPoint Y (IsLocalRing.closedPoint k) = w)
    (free : locallyFreeOne L) (zero : ∀ j, Subsingleton Γ(bundle L j,⊤))
    (van : ∀ j, affineAcyclic (bundle L j))

namespace ChartProduct


variable (reg : RegularAlong X.hom
    (fun x => (sliceAt u inc₁ i x).left B.basePoint) D₁.functions)

variable [IsAlgClosed k] (e : AddMonoid.End G)
    (pr : ∀ z, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))
    (onto : ∀ z, ∃ x, inc₁ x = e z)

variable {A : OriginData D L}
    (idem : ∀ z, e (e z) = e z)
    (fixed : ∀ x, e (inc₁ x) = inc₁ x)
    (a : X ⟶ X) (act : ∀ z, u (.ofAdd z) ≫ a = u (.ofAdd (z - (e z + e z))))
    (F : A.FixedLift a.left)
    (ρ : Limit D L van →ₗ[k] Limit D L van)
    (compat : ∀ x, ρ ((A.tower van).project x) =
      (A.tower van).project (F.action free van x))

include reg pr onto idem fixed act compat in
theorem first_action :
    ∃ (c : P → kˣ) (h : D₁.functions.RegularChange (LocalFunctions.pullFrame D₁.M Neg.neg) D₁.M c),
      ∀ z y, ρ (inc D L van 1 (fromBase D L van 1
        (product p D E (affine_initial van) (C.multiply y) z))) =
      inc D L van 1 (fromBase D L van 1
        (product p D E (affine_initial van) (C.multiply (D₁.liftNegative h y)) z)) := by
  have ha := first_twice u e idem a act
  have proj := first_project u i p e pr split idem a act
  have sq := first_slice u inc₁ i p e pr split idem fixed a act
  obtain ⟨l,hl,hl'⟩ := F.on_base free van ρ compat ha (affine_initial van)
  obtain ⟨c,h,hc⟩ := C.lift_of_products free proj (alongSection l)
    (fun y => by
      obtain ⟨t,ht⟩ := C.complete free reg e pr onto (chain proj (C.multiply y) (alongSection l))
      exact ⟨t,ht.symm⟩)
    (C.negated_zeros free proj (alongSection l) sq ha hl)
  refine ⟨c,h,fun z y => ?_⟩
  rw [hl']
  apply congrArg (inc D L van 1)
  apply congrArg (fromBase D L van 1)
  unfold product
  refine (pullFirstOver_comp E D D (Over.w p) F.over (Over.w p) proj
    (affine_initial van) (affine_initial van) _ _ z).trans ?_
  exact congrArg (fun m => pullFirstOver (Over.w p) E D (affine_initial van) m z) (hc y)

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
