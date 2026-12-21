import ACSP.QuotientDualDegrees
import ACSP.PolarKernelCoordinates

/-! # The initial kernel from the index and the labeling of dual points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
open LocalFrameMap Index Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
open ACSP.Inversion.Integrality
open ACSP.Arithmetic.HamiltonSplit

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom] [IsReduced X.left]
variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable {X₀ X₁ P₀ H₀ : Type}
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup P₀] [AddCommGroup H₀]
    {W : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × I)}
    {q : TateQuotient W X₀}
    [CharZero B] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {B₀ : QuaternionModel F B} {ha : B₀.a = -1} {hb : B₀.b = -1}
    {w : HamiltonCurve.Omega k} {sig : Signature H σ e a}
    {S : Choices B₀ (sig.diagonal m)} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    {A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
namespace QuotientGeometry

attribute [local instance] yg pg zg yp zp yr yc pm im bm jm rm ringR groupPic

variable {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard (q.integralRing w) P₀ A.matrix} {M : X.left.Modules}
    (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M)

open OddCohomology
set_option maxHeartbeats 2500000



attribute [local instance] FullPower.ringR FullPower.groupPic
variable (Q : FullPower G) {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (v : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))


variable {G Q v} (R : DualDegrees G Q v)
    [IsProper Y.hom] [AlgebraicGeometry.IsReduced G.Z.left]
    (D : SelectedGeometry G)
    (line : locallyFreeOne (G.downstairs (C.bundle s₀.f)))
local notation "φ" => R.associated (C.bundle s₀.f)
local notation "N₀" => G.downstairs (C.bundle s₀.f)

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] in
include D line in
theorem DualDegrees.original_length :
    kernelLength φ ((Q.mumford.h N₀ 1 : ℤ)^2) := by
  have iso : Nonempty (N₀ ≅ G.downstairs (1 • C.bundle s₀.f)) := by rw [one_smul]; exact ⟨Iso.refl _⟩
  obtain ⟨nz,eq⟩ := G.full_euler Q D 1 (by decide) N₀ line iso
  have len := R.rr D (C.bundle s₀.f) N₀ line ⟨Iso.refl _⟩ nz
  rwa [eq,neg_sq] at len

def DualDegrees.coordinates : KernelCoordinates φ :=
  KernelCoordinates.of_finite _ (R.original_length D line).1

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] in
theorem DualDegrees.origin_local : IsLocalRing (R.coordinates D line).R := by
  have := R.hom (C.bundle s₀.f)
  exact (R.coordinates D line).local_ring G.V₀ v _ (R.action _) (s₀.bundle_kernel C)

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] in
theorem DualDegrees.origin_rank :
    Module.finrank k (R.coordinates D line).R = (Q.mumford.h N₀ 1)^2 := by
  have hs := (R.original_length D line).2 _ ⟨(R.coordinates D line).original⟩
  exact_mod_cast hs.symm

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
