import ACSP.TateEvaluationPoint

/-!
# Direct images and translations at finite prime levels

Use one multiplication map for the original external product. At a
prime p use pullback by multiplication by p, then translation by any
point of order p² on the first factor. Neither a normalization of the
geometric lifts nor a choice of local symplectic coordinates occurs in
these data. Only the vanishing of the section at a point is tested.
-/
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
variable [CharP k 2]
    {X : Scheme.{0}} {o : X} {s : X ⟶ X} {p : X ⟶ Spec (CommRingCat.of k)}
    {D₀ : Atlas X s o} {M : X.Modules}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M} {over : s ≫ p = p}
    {C : SquareChart η D₀ over} {H : Operators A S i} {first : Submodule k Z}
    {ev : FieldAt v → Y →ₗ[k] k}


variable {B₁ X₀ : Type} [AddCommGroup B₁] [AddCommGroup X₀]
    {T : TateLevels F I k Z X₀} {inc : B₁ →+ X₀} {value : B₁ → Y →ₗ[k] k}
    {r : A.Δ}

/-- The original direct image and its restriction to the fiber at zero. -/
structure InitialSections (T : TateLevels F I k Z X₀) (C : SquareChart η D₀ over)
    (value : B₁ → Y →ₗ[k] k) where
  initial : X.Modules
  reflect : initial ⟶ (Scheme.Modules.pushforward s).obj initial
  multiply : Y → (M ⟶ initial)
  equivariant : ∀ y, Equivariant (multiply y) η reflect
  ordinary : cycles p D₀ initial →ₗ[k] (T.level 1).space
  product : Y →ₗ[k] term p initial D₀ {o}
  product_eq : ∀ y, onSections p (multiply y) (region D₀ {o}) C.τ = product y
  atPoint : B₁ → term p initial D₀ {o} →ₗ[k] k
  evaluate : ∀ x y, atPoint x (product y) = 0 ↔ value x y = 0

/-- Maps on the direct image at level j. A lift over a point x need
only act on the pullback of the initial cohomology. -/
structure PrimeSections (r : A.Δ) (inc : B₁ →+ X₀) (G : InitialSections T C value)
    (j : OddIndex) where
  higher : X.Modules
  reflect : higher ⟶ (Scheme.Modules.pushforward s).obj higher
  ideal : IdealComparison C.toBasisAtZero higher E
  compatible : ∀ z, A.middle r (ideal.compare z) =
    ideal.compare (reflectCycles D₀ reflect over z)
  pull : G.initial ⟶ higher
  equivariant : Equivariant pull G.reflect reflect
  atPoint : B₁ → term p higher D₀ {o} →ₗ[k] k
  pullback : ∀ x u, atPoint x (onSections p pull (region D₀ {o}) u) = 0 ↔
    G.atPoint (j.n • x) u = 0
  lift : ∀ x : B₁, addOrderOf x = j.n^2 →
    ∃ (g : (T.level j).T) (f : higher ⟶ higher),
      (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc x ∧
      Equivariant f reflect reflect ∧
      (∀ u, ideal.atZero (onSections p f (region D₀ {o}) u) = 0 ↔ atPoint x u = 0) ∧
      ∀ z, E.π (ideal.compare (onCycles p D₀ (pull ≫ f) z)) =
        ((T.level j).ρ g ⟨(G.ordinary z).val,
          T.tower.incl (show (1 : OddIndex) ≤ j from ⟨j,(mul_one j).symm⟩)
            (G.ordinary z).property⟩).val

omit [CharP k 2] in
theorem equal_vanishing (f g : Y →ₗ[k] k) (h : ∀ y, f y = 0 ↔ g y = 0) :
    ∃ c : kˣ, ∀ y, f y = c.val * g y := by
  by_cases zero : ∀ y, g y = 0
  · exact ⟨1,fun y => by rw [(h y).mpr (zero y),zero, mul_zero]⟩
  obtain ⟨a,ha⟩ := not_forall.mp zero
  have hf := mt (h a).mp ha
  refine ⟨Units.mk0 (f a / g a) (div_ne_zero hf ha),fun y => ?_⟩
  have e := (h (g a • y - g y • a)).mpr (by
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
  change f y = f a / g a * g y
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm,e,mul_comm]

variable [IsAlgClosed k] {G : InitialSections T C value}

set_option maxHeartbeats 750000 in
theorem PrimeSections.sheaf_products
    (P : PrimeSections H.pointAt inc G v.index)
    (translation : H.u = T.tower.translation)
    (a : FieldAt v →+ B₁) (ker : ∀ x, a x = 0 ↔ x ∈ ringAt v)
    (line : ∀ x, inc (a x) = T.q v (ReflectionRoot.shift i x)) :
    Nonempty (SheafProducts (v := v) H C (T.level 1).space (fun t => value (a t))) := by
  have lifts (t : v.opposites) := P.lift (t.lift a) (t.order a ker)
  choose g f hg he hv hc using lifts
  refine ⟨{
    initial := G.initial
    higher := P.higher
    reflection := P.reflect
    multiply := G.multiply
    shift := fun t => P.pull ≫ f t
    equivariant := fun t y => (G.equivariant y).comp (P.equivariant.comp (he t))
    ordinary := G.ordinary
    ideal := P.ideal
    reflect := P.compatible
    translated := ?_
    fiber := ?_ }⟩
  · intro t
    obtain ⟨c,hc'⟩ := t.translation T i inc a line _ (hg t)
    refine ⟨c,fun z => ?_⟩
    rw [translation,hc]
    exact hc' ⟨(G.ordinary z).val,T.tower.incl
      (show (1 : OddIndex) ≤ v.index from ⟨v.index,(mul_one _).symm⟩) (G.ordinary z).property⟩
  intro t
  let m := (P.ideal.atZero.comp (onSections p (P.pull ≫ f t) (region D₀ {o}))).comp G.product
  have test (y : Y) : m y = 0 ↔ value (a t.val) y = 0 := by
    change P.ideal.atZero (onSections p (f t) (region D₀ {o})
      (onSections p P.pull (region D₀ {o}) (G.product y))) = 0 ↔ _
    rw [hv,P.pullback,G.evaluate,show v.index.n = v.p from rfl,t.multiple]
  obtain ⟨c,hc'⟩ := equal_vanishing _ _ test
  refine ⟨c,fun y => ?_⟩
  change P.ideal.atZero (onSections p (P.pull ≫ f t) (region D₀ {o})
    (onSections p (G.multiply y) (region D₀ {o}) C.τ)) = _
  rw [G.product_eq]
  exact hc' y

end HamiltonSplit
end
end ACSP.Arithmetic
