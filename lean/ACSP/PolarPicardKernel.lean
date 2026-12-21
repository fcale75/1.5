import ACSP.UniversalKernelPairing
import ACSP.LocalPicardTwist

/-! # The relative Picard class and the canonical pairing, without choosing a lift -/
namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme
open Algebra.TensorProduct (includeLeft includeRight productMap)
noncomputable section
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : LocalFrameMap.locallyFreeOne C.L)
local notation "R₂" => D.R ⊗[k] D.R
local notation "orig" => productMap D.origin D.origin
local notation "van" => C.scalarAcyclic line D.R
local notation "van₂" => C.scalarAcyclic line (R₂)
local notation "pt" => Subtype.val (universal D)
set_option maxHeartbeats 4000000


open Scheme.Modules

/-- The restriction of the polarization identity to the universal kernel point.
The translate of the line and the original line have the same relative class. -/
def PicardIdentity : Prop :=
  BaseTwist (C.fromScalars D.origin van).projection.left
    (C.scalarLine D.R) ((pullback (C.shift D.origin van pt).left).obj (C.scalarLine D.R))

/-- The zero-class property of the morphism to the relative Picard functor,
restricted to finite augmented local algebras. -/
def Classifies (φ : C.overSpace ⟶ Y) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] [FiniteDimensional k A] [IsLocalRing A]
    (a : A →ₐ[k] k) (x : base k A ⟶ C.overSpace), x ≫ φ = 1 →
      BaseTwist (C.fromScalars a (C.scalarAcyclic line A)).projection.left
        (C.scalarLine A)
        ((pullback (C.shift a (C.scalarAcyclic line A) x).left).obj (C.scalarLine A))

variable [IsLocalRing D.R]

theorem identity_of_classifies (h : Classifies C line φ) : PicardIdentity C D line :=
  h D.R D.origin pt (universal D).property

theorem exists_lift (h : PicardIdentity C D line) : Nonempty (Lift C D line) := by
  obtain ⟨i⟩ := BaseTwist.trivial h
  exact ⟨i.symm⟩

variable [IsCommMonObj C.overSpace] [CharP k 2] [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
    (h : PicardIdentity C D line)

include h in
theorem exists_pairing : ∃! a : (R₂)ˣ, ∀ t : Lift C D line, Ratio C D line t a := by
  obtain ⟨t⟩ := exists_lift C D line h
  obtain ⟨a,ha,uniq⟩ := unique C D line t
  exact ⟨a,fun w => independent C D line t w ha,fun b hb => uniq b (hb t)⟩

def pairing (h : PicardIdentity C D line) : (R₂)ˣ :=
  (exists_pairing C D line h).exists.choose

theorem pairing_value (t : Lift C D line) : Ratio C D line t (pairing C D line h) :=
  (exists_pairing C D line h).exists.choose_spec t

theorem perfect_iff (t : Lift C D line) :
    Perfect C D line t ↔ Function.Injective
      (fun f : D.R →ₗ[k] k => contract f (pairing C D line h).val) := by
  constructor
  · rintro ⟨a,ha,inj⟩
    have eq := (unique C D line t).unique (show Ratio C D line t a from ha)
      (pairing_value C D line h t)
    exact eq ▸ inj
  exact fun inj => ⟨_,pairing_value C D line h t,inj⟩

end
end ACSP.Inversion.UniversalShift
