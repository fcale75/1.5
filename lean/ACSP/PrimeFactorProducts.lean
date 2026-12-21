import ACSP.PrimeFactorSections

/-! # The translated products at the two opposite points -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {v : OddPlace F}


open AlgebraicGeometry CategoryTheory Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech
open scoped TensorProduct
variable [CharP k 2]
    {X : Scheme.{0}} {o : X} {s : X ⟶ X} {p : X ⟶ Spec (CommRingCat.of k)}
    {D₀ : Atlas X s o} {M : X.Modules}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M} {over : s ≫ p = p}
    {C : SquareChart η D₀ over} {H : Operators A S i} {first : Submodule k Z}
    {ev : FieldAt v → Y →ₗ[k] k}


variable {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}


namespace PrimeFactors
variable {cross : (Y ⊗[k] firstCohomology p D₀ M) ≃ₗ[k] (T.level 1).space}
    {j : OddIndex} (R : PrimeFactors r inc C value T cross j)
    {L : Type} [Fintype L] (b : Basis L k Y)

omit [DecidableEq I] [CharZero D] in
theorem translated_class (g : (T.level j).T) (f : R.W →ₗ[k] R.W)
    (hf : ∀ w z, R.higher (f w ⊗ₜ[k] z) = (T.level j).ρ g (R.higher (w ⊗ₜ[k] z)))
    (z : Y ⊗[k] firstCohomology p D₀ M) :
    R.higher (TensorProduct.map (f.comp R.pull) (firstMap p D₀ R.u) z) =
      (T.level j).ρ g (includeOne T j (cross z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul y z => rw [TensorProduct.map_tmul,LinearMap.comp_apply,hf,R.pull_class]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,hx,hy]

omit [DecidableEq I] [CharZero D] in
theorem translated (g : (T.level j).T) (f : R.W →ₗ[k] R.W)
    (hf : ∀ w z, R.higher (f w ⊗ₜ[k] z) = (T.level j).ρ g (R.higher (w ⊗ₜ[k] z)))
    (z : cycles p D₀ (copies M L)) :
    E.π (R.ideal.compare (onCycles p D₀ (factorMap b R.basis R.u (f.comp R.pull) p) z)) =
      ((T.level j).ρ g (includeOne T j ((externalSections T C value b cross).ordinary z))).val := by
  rw [R.forget,factorMap_class,R.translated_class g f hf]
  rfl

variable [IsAlgClosed k]

set_option maxHeartbeats 1150000 in
theorem sheaf_products (b : Basis L k Y)
    (P : PrimeFactors H.pointAt inc C value T cross v.index)
    (translation : H.u = T.tower.translation)
    (a : FieldAt v →+ B₁) (ker : ∀ x, a x = 0 ↔ x ∈ ringAt v)
    (line : ∀ x, inc (a x) = T.q v (ReflectionRoot.shift i x)) :
    Nonempty (SheafProducts (v := v) H C (T.level 1).space (fun t => value (a t))) := by
  have lifts (t : v.opposites) := P.lift (t.lift a) (t.order a ker)
  choose g f hg hv hc using lifts
  let G := externalSections T C value b cross
  let shift (t : v.opposites) := factorMap b P.basis P.u ((f t).comp P.pull) p
  refine ⟨{
    initial := copies M L
    higher := copies P.P P.J
    reflection := copyReflect P.β P.J
    multiply := multiplyBy p M b
    shift := shift
    equivariant := fun t y => (multiplyBy_equivariant b over y).comp
      (factorMap_equivariant b P.basis P.u ((f t).comp P.pull) over P.equivariant)
    ordinary := G.ordinary
    ideal := P.ideal
    reflect := P.compatible
    translated := ?_
    fiber := ?_ }⟩
  · intro t
    obtain ⟨c,hc'⟩ := t.translation T i inc a line _ (hg t)
    refine ⟨c,fun z => ?_⟩
    unfold shift
    rw [translation,P.translated b (g t) (f t) (hc t)]
    exact hc' (includeOne T v.index (G.ordinary z))
  intro t
  let m := (P.ideal.atZero.comp (onSections p (shift t) (region D₀ {o}))).comp G.product
  have eq (y : Y) : m y =
      P.ideal.atZero (onSections p (multiplyBy p M b y ≫ shift t) (region D₀ {o}) C.τ) := by
    change P.ideal.atZero (onSections p (shift t) (region D₀ {o}) (G.product y)) = _
    rw [← G.product_eq]
    rfl
  have test (y : Y) : m y = 0 ↔ value (a t.val) y = 0 := by
    rw [eq]
    unfold shift
    rw [factorMap_product,P.fiber,LinearMap.comp_apply,hv,P.pull_value,
      show v.index.n = v.p from rfl,t.multiple]
  obtain ⟨c,hc'⟩ := equal_vanishing _ _ test
  exact ⟨c,fun y => (eq y).symm.trans (hc' y)⟩

end PrimeFactors
end HamiltonSplit
end
end ACSP.Arithmetic
