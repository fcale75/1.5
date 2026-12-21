import ACSP.SelectedFactorIsogeny
import ACSP.KernelCoverRetract

/-! # The first isogeny as a retract of the full quotient -/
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


open CategoryTheory.Limits Projection
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "K₀" => equalizer G.r (1 : G.Z ⟶ X)

variable {T : Over (Spec (CommRingCat.of k))} [GrpObj T] [IsProper T.hom] [IsReduced T.left]
variable (uT : Multiplicative (I → HamiltonCurve.Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ T))
    (incT : T ⟶ G.P)
    (posT : ∀ x, uT (.ofAdd x) ≫ incT = G.U (.ofAdd (TateQuotient.insertSelected i x)))

variable (backT : G.P ⟶ T)
    (dropT : ∀ x, G.U (.ofAdd x) ≫ backT = uT (.ofAdd (fun j => x (i,j))))

omit [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] [IsProper X.hom] in
include uT posT dropT in
theorem selected_split : incT ≫ backT = 𝟙 T := by
  apply proper_ext
  intro x
  obtain ⟨y,rfl⟩ := uT.surjective x
  change uT (.ofAdd y.toAdd) ≫ incT ≫ backT = _
  rw [← Category.assoc,posT,dropT,Category.comp_id]
  simp [TateQuotient.insertSelected]

omit [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] [IsProper X.hom]
    [IsProper T.hom] [IsReduced T.left] in
include uT posT dropT in
theorem selected_square [IsProper G.P.hom] [IsReduced G.P.left] :
    backT ≫ incT ≫ G.p = G.p ≫ first G.r G.j G.split ≫ inclusion G.r := by
  apply proper_ext
  intro x
  obtain ⟨y,rfl⟩ := G.U.surjective x
  change G.U (.ofAdd y.toAdd) ≫ backT ≫ incT ≫ G.p = G.U (.ofAdd y.toAdd) ≫ _
  rw [← Category.assoc,dropT,← Category.assoc,posT,G.full,TateQuotient.insertSelected_keep,
    ← Category.assoc,G.full,first_inclusion,GrpObj.comp_div,Category.comp_id,G.proj,
    ← map_div,← ofAdd_sub,sub_sub_cancel,q.projector_quotient]

omit [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
include uT posT dropT in
theorem selected_cover [IsProper G.P.hom] [IsReduced G.P.left] [Etale G.p.left] :
    let f := (incT ≫ G.p) ≫ first G.r G.j G.split
    IsFinite f.left ∧ Etale f.left ∧ Surjective f.left :=
  cover_retract G.r G.j G.split G.p incT backT (G.selected_split uT incT posT backT dropT)
    (G.selected_killed uT incT posT) (G.selected_onto uT incT posT)
    (G.selected_square uT incT posT backT dropT)

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
