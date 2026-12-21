import ACSP.CechProductBoundary
import ACSP.SectionCocycles

/-!
# Multiplication and two translations on the complementary factor

Use the direct images of the bundles on the full product. At level
one project onto the complementary factor. At the higher level compose
that projection with multiplication by p on the complementary factor.
The two translations act on the first factor, so the pullbacks give
ordinary morphisms of sheaves on the same base. A translation may
be given by any theta lift. We absorb its scalar into the map on
ideal cohomology.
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

structure SheafProducts (H : Operators A S i) (C : SquareChart η D₀ over)
    (first : Submodule k Z) (ev : FieldAt v → Y →ₗ[k] k) where
  initial : X.Modules
  higher : X.Modules
  reflection : higher ⟶ (Scheme.Modules.pushforward s).obj higher
  multiply : Y → (M ⟶ initial)
  shift : v.opposites → (initial ⟶ higher)
  equivariant : ∀ t y, Equivariant (multiply y ≫ shift t) η reflection
  ordinary : cycles p D₀ initial →ₗ[k] first
  ideal : IdealComparison C.toBasisAtZero higher E
  reflect : ∀ z, A.middle H.pointAt (ideal.compare z) =
    ideal.compare (reflectCycles D₀ reflection over z)
  translated : ∀ t : v.opposites, ∃ a : kˣ, ∀ z,
    H.u v (ReflectionRoot.shift i t.val) (ordinary z).val =
      a.val • E.π (ideal.compare (onCycles p D₀ (shift t) z))
  fiber : ∀ t : v.opposites, ∃ c : kˣ, ∀ y,
    ideal.atZero (onSections p (multiply y ≫ shift t) (region D₀ {o}) C.τ) = c.val * ev t.val y

namespace SheafProducts
variable (G : SheafProducts H C first ev)

def products : cycles p D₀ M →ₗ[k] Y →ₗ[k] cycles p D₀ G.initial :=
  let b := Module.Free.chooseBasis k Y
  (b.constr k (fun i => onCycles p D₀ (G.multiply (b i)))).flip

theorem products_basis (w : cycles p D₀ M) (j : Module.Free.ChooseBasisIndex k Y) :
    G.products w ((Module.Free.chooseBasis k Y) j) =
      onCycles p D₀ (G.multiply ((Module.Free.chooseBasis k Y) j)) w := by
  rw [products,LinearMap.flip_apply,Module.Basis.constr_basis]

def base : cycles p D₀ M →ₗ[k] Y →ₗ[k] Z :=
  (LinearMap.llcomp k Y _ _ (first.subtype.comp G.ordinary)).comp G.products

def mul (t : v.opposites) : cycles p D₀ M →ₗ[k] Y →ₗ[k] N :=
  (LinearMap.llcomp k Y _ _ (G.ideal.compare.comp (onCycles p D₀ (G.shift t)))).comp G.products

theorem mul_basis (t : v.opposites) (w : cycles p D₀ M) (j : Module.Free.ChooseBasisIndex k Y) :
    G.mul t w ((Module.Free.chooseBasis k Y) j) = G.ideal.compare
      (onCycles p D₀ (G.multiply ((Module.Free.chooseBasis k Y) j) ≫ G.shift t) w) := by
  change G.ideal.compare (onCycles p D₀ (G.shift t)
    (G.products w ((Module.Free.chooseBasis k Y) j))) = _
  rw [G.products_basis,map_composite]

variable [IsAlgClosed k] [LocallyOfFiniteType p]
  [IsAffineHom (CategoryTheory.Limits.pullback.diagonal (CategoryTheory.Limits.terminal.from X))]
  {inv : s ≫ s = 𝟙 X} (lin : Linearized η inv) (van : indexOne p M D₀)
  (only : OnlyOrigin p s o)

local notation "V" => geometricCover C lin van only

theorem boundary (t : v.opposites) :
    ∃ c : kˣ, ∀ (a : (V).C 0) y,
      G.mul t ((V).boundary a) y = E.ι ((V).ev a * (c.val * ev t.val y)) := by
  obtain ⟨c,hc⟩ := G.fiber t
  refine ⟨c,fun a y => ?_⟩
  let rhs := E.ι.comp ((V).ev a • (c.val • ev t.val))
  have eq : G.mul t ((V).boundary a) = rhs := by
    apply (Module.Free.chooseBasis k Y).ext
    intro j
    erw [G.mul_basis,product_value C lin van only G.ideal,hc]
    rfl
  exact LinearMap.congr_fun eq y

theorem reflection_compat (t : v.opposites) (w : (V).Z) (y : Y) :
    A.middle H.pointAt (G.mul t w y) = G.mul t ((V).onZ w) y := by
  have eq : (A.middle H.pointAt).toLinearMap.comp (G.mul t w) =
      G.mul t ((V).onZ w) := by
    apply (Module.Free.chooseBasis k Y).ext
    intro j
    erw [LinearMap.comp_apply,LinearEquiv.coe_coe,G.mul_basis,G.mul_basis,G.reflect,
      map_reflect D₀ (G.equivariant t _)]
    rfl
  exact LinearMap.congr_fun eq y

def cocycles : SectionCocycles H (V) first ev where
  base := G.base
  mul t := (G.translated t).choose.val • G.mul t
  boundary t := by
    obtain ⟨c,hc⟩ := G.boundary lin van only t
    let a := (G.translated t).choose
    refine ⟨a*c,fun b y => ?_⟩
    change a.val • G.mul t ((V).boundary b) y = _
    rw [hc,← map_smul,smul_eq_mul,Units.val_mul]
    congr 1
    ring
  reflect t w y := by
    let a := (G.translated t).choose
    change A.middle H.pointAt (a.val • G.mul t w y) = a.val • G.mul t ((V).onZ w) y
    rw [map_smul,G.reflection_compat lin van only]
  translate t w y := by
    change _ = E.π ((G.translated t).choose.val • G.mul t w y)
    rw [map_smul]
    exact (G.translated t).choose_spec (G.products w y)
  integral w y := (G.ordinary (G.products w y)).property

end SheafProducts

end HamiltonSplit
end
end ACSP.Arithmetic
