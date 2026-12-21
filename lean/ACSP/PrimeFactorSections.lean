import ACSP.CechFactorClass

/-! # Data on the two factors at a prime level

The two Künneth formulas are tested on pure tensors. Pullback acts on
both factors. The theta lift acts only on the space of sections of
the first factor. On the second factor P is the direct image of the
pulled back bundle under multiplication by the prime.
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


def includeOne (T : TateLevels F I k Z X₀) (j : OddIndex) :
    (T.level 1).space →ₗ[k] (T.level j).space :=
  Submodule.inclusion (T.tower.incl (show (1 : OddIndex) ≤ j from ⟨j,(mul_one j).symm⟩))

structure PrimeFactors (r : A.Δ) (inc : B₁ →+ X₀) (C : SquareChart η D₀ over)
    (value : B₁ → Y →ₗ[k] k) (T : TateLevels F I k Z X₀)
    (cross : (Y ⊗[k] firstCohomology p D₀ M) ≃ₗ[k] (T.level 1).space) (j : OddIndex) where
  W : Type
  [groupW : AddCommGroup W]
  [moduleW : Module k W]
  J : Type
  [finiteJ : Fintype J]
  basis : Basis J k W
  P : X.Modules
  β : P ⟶ (Scheme.Modules.pushforward s).obj P
  u : M ⟶ P
  equivariant : Equivariant u η β
  pull : Y →ₗ[k] W
  eval : B₁ → W →ₗ[k] k
  pull_value : ∀ x y, eval x (pull y) = 0 ↔ value (j.n • x) y = 0
  higher : (W ⊗[k] firstCohomology p D₀ P) ≃ₗ[k] (T.level j).space
  pull_class : ∀ y z, higher (pull y ⊗ₜ[k] firstMap p D₀ u z) =
    includeOne T j (cross (y ⊗ₜ[k] z))
  lift : ∀ x : B₁, addOrderOf x = j.n^2 →
    ∃ (g : (T.level j).T) (f : W →ₗ[k] W),
      (T.torsion j).label (.ofMul ((T.level j).E.q g)) = inc x ∧
      (∀ w, eval 0 (f w) = 0 ↔ eval x w = 0) ∧
      ∀ w z, higher (f w ⊗ₜ[k] z) = (T.level j).ρ g (higher (w ⊗ₜ[k] z))
  ideal : IdealComparison C.toBasisAtZero (copies P J) E
  compatible : ∀ z, A.middle r (ideal.compare z) =
    ideal.compare (reflectCycles D₀ (copyReflect β J) over z)
  forget : ∀ z, E.π (ideal.compare z) =
    (higher (toTensor basis p D₀ P ((delta p D₀ (copies P J)).range.mkQ z))).val
  fiber : ∀ w, ideal.atZero (onSections p (u ≫ multiplyBy p P basis w)
    (region D₀ {o}) C.τ) = 0 ↔ eval 0 w = 0

attribute [instance] PrimeFactors.groupW PrimeFactors.moduleW PrimeFactors.finiteJ

end HamiltonSplit
end
end ACSP.Arithmetic
