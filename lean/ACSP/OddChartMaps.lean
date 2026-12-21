import ACSP.OddChartRestriction
import ACSP.OddSquareInclusion

/-! # Restriction and inclusion with the same action on the complementary factor -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k P G : Type} [Field k] [AddCommGroup P] [AddCommGroup G]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (inc₁ : P →+ G) (i : Y ⟶ X)
    {L : X.left.Modules} {N : Y.left.Modules}

set_option maxHeartbeats 2600000
variable (p : X ⟶ Y) [IsMonHom p] (split : i ≫ p = 𝟙 Y)
    (kill : ∀ x, u (.ofAdd (inc₁ x)) ≫ p = 1)

namespace SliceBundle
variable {u inc₁ i} (S : SliceBundle u inc₁ i L N)
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {w : Y.left} (E : Atlas Y.left (inverseMap Y) w)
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

variable [IsAlgClosed k]
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from Y.left))]
    {phi : N ⟶ (pushforward (inverseMap Y)).obj N}
    {over : inverseMap Y ≫ Y.hom = Y.hom} {inv : inverseMap Y ≫ inverseMap Y = 𝟙 _}
    (B₀ : SquareChart phi E over) (lin : Linearized phi inv)
    (atPt : B₀.point ≫ (E.affine w).fromSpec = identityPoint Y)
    (idx : indexOne Y.hom N E) (only : OnlyOrigin Y.hom (inverseMap Y) w)
local notation "V" => geometricCover B₀ lin idx only
local notation "A" => evaluationSheaf D ex free zero van
local notation "T" => C.complement ey free zero

include atPt in
theorem both_maps (Q : (V).Square) {a c : X.left ⟶ X.left}
    (F : (A).FixedLift a) (J : (A).FixedLift c)
    (reflect : i.left ≫ a = inverseMap Y ≫ i.left)
    (fixed : i.left ≫ c = i.left) :
    ∃ (t : ((T).tower S.levels).Total →ₗ[k] ((T).tower S.levels).Total)
      (R : ACSP.Inversion.Pull ((A).tower van).evaluation ((T).tower S.levels).evaluation (F.action free van) t)
      (I : ACSP.Inversion.Pull Q.seq ((T).tower S.levels).evaluation (V).onIdeal t)
      (base : (V).H ≃ₗ[k] firstCohomology Y.hom E N),
      (∀ z, inc E N S.levels 1 (fromBase E N S.levels 1 (base z)) = I.classes z) ∧
      R.classes = S.atOrigin D E van ∧ Function.Surjective R.middle ∧
      ∀ z, R.middle (J.action free van z) = R.middle z := by
  let H := S.factorLift D E ey free (C.no_sections free zero) (identityPoint_fixed Y)
    reflect F (inverseMap_over Y) inverse_times
  let r : S.RigidAtZero D E (A) (T) :=
    S.rigid_target D E van ex ey free zero (C.no_sections free zero)
  obtain ⟨I,base,hI⟩ := S.initial_inclusion E ey free (C.no_sections free zero)
    B₀ lin atPt idx only H Q
  refine ⟨H.action S.line S.levels,S.pullFixed D E van free F H r reflect,I,base,hI,rfl,
    C.onto_ideal D free van (A) (T) r,fun z => ?_⟩
  have h : i.left ≫ c = 𝟙 Y.left ≫ i.left := fixed.trans (Category.id_comp _).symm
  have v := (S.pullFixed D E van free J (T).identityLift r h).comm z
  exact v.trans ((T).identity_action S.line S.levels _)

end ChartProduct
end SliceBundle
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
