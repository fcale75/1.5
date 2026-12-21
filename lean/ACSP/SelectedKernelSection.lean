import ACSP.SelectedPowerGeometry

/-! # A section on the kernel from the selected power -/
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

attribute [local instance] SelectedGeometry.tg SelectedGeometry.tp SelectedGeometry.tr SelectedGeometry.ringR
  SelectedGeometry.groupPic

variable (D : SelectedGeometry G)


variable [IsReduced G.Z.left]
local notation "E₀" => onKernel G.r G.downstairs

omit [IsTotallyReal F] [AlgebraicGeometry.IsReduced X.left] in
def selected_index (D : SelectedGeometry G) (line : ∀ a, locallyFreeOne (G.downstairs a)) :
    FactorIndex i W.index C (fun a => E₀ a) := by
  let π₀ := (D.insert ≫ G.p) ≫ first G.r G.j G.split
  have := D.pp
  have := D.pr
  have := (G.full_cover D).2.1
  have cover := G.selected_cover D.coordinates D.insert D.ins D.project D.proj
  have eq : π₀ ≫ inclusion G.r = D.insert ≫ G.p :=
    factor_inclusion G.r G.j G.split _ (G.selected_killed D.coordinates D.insert D.ins)
  refine ⟨D.R,D.Pic,D.incl,D.data,D.ρ,D.inj,D.compat,D.pull,D.natural,
    D.mumford.restrict π₀ cover (fun a => E₀ a) ?_ D.pull ?_⟩
  · intro a x
    obtain ⟨U,hx,t,ht⟩ := line a ((inclusion G.r).left x)
    exact ⟨(inclusion G.r).left ⁻¹ᵁ U,hx,_,inverseImage_frame (inclusion G.r).left ht⟩
  · intro a
    exact ⟨compositePull (G.downstairs a) (g := (π₀).left) (f := (inclusion G.r).left)
      (congrArg (fun z : D.T ⟶ G.Z => z.left) eq) ≪≫ D.classes a⟩

omit [AlgebraicGeometry.IsReduced X.left] in
include D in
theorem selected_section (line : ∀ a, locallyFreeOne (G.downstairs a)) :
    ∃ s : Γ(E₀ (C.poincare s₀.f),⊤), s ≠ 0 :=
  FactorIndex.effective sig b i s₀ C G.positive W.bounds.choose_spec.odd.pos
    (G.selected_index D line)

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
