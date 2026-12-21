import ACSP.ComplementPowerVanishing
import ACSP.OddFullVanishing
import ACSP.OddSymmetricPull

/-! # Vanishing descends to the complement at every odd level -/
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


open Scheme.Modules
local notation "B₁" => G.downstairs (C.bundle s₀.f)

omit [IsTotallyReal F] [AlgebraicGeometry.IsReduced X.left] in
theorem complement_onto :
    Surjective (G.inc ≫ G.p ≫ G.r).left ∧ G.inc ≫ G.p = (G.inc ≫ G.p ≫ G.r) ≫ G.j := by
  let e₀ := q.action w (q.projector ha hb b h i)
  let v := summandEquiv G.V₀ e₀ G.j G.r G.split G.proj
  let ins := TateQuotient.insertOther (J := I) (k := k) i
  let g := q.otherMap ha hb b h i
  have eq (y) : (g y).val = q.φ (ins y) := rfl
  have onP := summand_on_points G.V₀ e₀ G.j G.r G.split G.proj G.U G.u G.p G.inc q.φ ins g
    G.full G.pos eq
  have sqr := summand_square G.V₀ e₀ G.j G.r G.split G.proj G.U G.u G.p G.inc q.φ ins g
    G.full G.pos eq
  exact ⟨proper_surjective _ (points_surjective _ G.u v g onP (q.otherMap_onto ha hb b h i)),sqr⟩

theorem complement_zero (line : locallyFreeOne M) (j : OddIndex)
    (multiple : Nonempty ((Scheme.Modules.pullback ((𝟙 G.Z)^j.n).left).obj B₁ ≅
      G.downstairs (j.n^2 • C.bundle s₀.f))) :
    Subsingleton Γ(OddCohomology.bundle M j,⊤) := by
  let π := G.inc ≫ G.p ≫ G.r
  obtain ⟨sur,sq⟩ := G.complement_onto
  have commute : ((𝟙 X)^j.n) ≫ G.j = G.j ≫ ((𝟙 G.Z)^j.n) := by
    rw [pow_comp,Category.id_comp,comp_pow,Category.comp_id]
  let eq := congrArg (fun t : X ⟶ G.Z => t.left) commute
  let iso := (Scheme.Modules.pullback (times X j)).mapIso G.restriction ≪≫
    compositePull B₁ (g := ((𝟙 X)^j.n).left) (f := G.j.left) eq ≪≫
    (compositePull B₁ (g := G.j.left) (f := ((𝟙 G.Z)^j.n).left) rfl).symm ≪≫
    (Scheme.Modules.pullback G.j.left).mapIso multiple.some
  let up := restrictedRepresentative sq G.classes iso
  have van := G.positive_multiple_zero _ (pow_pos j.odd.pos 2) _ ⟨up⟩
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  have free := free_bundle M line j
  have upstairs : locallyFreeOne ((Scheme.Modules.pullback π.left).obj (OddCohomology.bundle M j)) := by
    intro x
    obtain ⟨U,hx,t,ht⟩ := free (π.left x)
    exact ⟨π.left ⁻¹ᵁ U,hx,_,inverseImage_frame π.left ht⟩
  refine ⟨fun v w => sub_eq_zero.mp ?_⟩
  apply closed_detection free
  intro x hx _ gen
  obtain ⟨y,rfl⟩ := sur.1 x
  let a := Iso.refl ((Scheme.Modules.pullback π.left).obj (OddCohomology.bundle M j))
  have z := (alongSection_near a (line_of_free free) y hx _).mpr gen
  have zero : (alongSection a).app ⊤ (v - w) = 0 := van.elim _ _
  apply zero_not_generator upstairs y (U := ⊤) (by trivial)
  rw [zero] at z
  exact z

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech
