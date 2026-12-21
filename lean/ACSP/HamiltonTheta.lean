import ACSP.HamiltonProduct
import ACSP.ChangeInvertedLevel
import ACSP.ThetaWeight

/-!
# The initial level acts trivially

The geometric data here are a representation of the theta group,
the Riemann–Roch dimension, the action of the level subgroup on
lifts, and the pullback from the inversion calculation.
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
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

namespace Operators

variable {H : Operators A S i}
    {R T K U L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : PolarizationDuality k R} {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U L'} {P : UniversalTheta Ω C C'}

structure Geometry (A : Inversion.Action E (B.hermitian d).group) (S : Choices B d)
    (W : Submodule k Z) (P : UniversalTheta Ω C C')
    (J : Type) [Fintype J] [DecidableEq J] where
  basis : Basis J k W
  theta : P.WeightOne J
  riemann_roch : finrank k W ^ 2 = finrank k R
  action : ∀ (g : A.Δ), (ρ) g.val ∈ S.box.level → ∀ stable : ∀ z ∈ W, A.classes g z ∈ W,
    theta.Symmetry basis ((A.classes g).toLinearMap.restrict stable)
  minus : inversion B d ∈ A.Δ
  cover : Cover k
  square : cover.Square
  pull : Pull square.seq E cover.onIdeal (A.middle ⟨inversion B d,minus⟩).toLinearMap
  mem : ∀ x, pull.classes x ∈ W

abbrev InitialGeometry (H : Operators A S i) (P : UniversalTheta Ω C C')
    (J : Type) [Fintype J] [DecidableEq J] := Geometry A S H.initial P J

namespace InitialGeometry

variable (G : InitialGeometry H P J)

def initial : H.Initial where
  coefficients := G.theta.operators G.basis G.riemann_roch
  commute g h := (G.action g h (H.stable g h)).commute G.theta G.basis G.riemann_roch
  minus := G.minus
  cover := G.cover
  square := G.square
  pull := G.pull
  mem := G.mem

include G in
theorem trivial [CharP k 2] [IsAlgClosed k] (g : A.Δ) (h : (ρ) g.val ∈ S.box.level) :
    ∀ z ∈ H.initial, A.classes g z = z :=
  (initial G).trivial g h

end InitialGeometry
end Operators

variable {H : Operators A S i}
    {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : PolarizationDuality k R} {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'} {P : UniversalTheta Ω C C'}

variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {E' : Evaluation k M W} {t : M →ₗ[k] M}

variable [CharP k 2] [IsAlgClosed k]

set_option maxHeartbeats 1600000 in
theorem hamilton_from_theta [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ)
    (cen : S.fixedAtOdd i)
    (J₀ : H.InitialGeometry P J) (G : ExternalProduct H D₁ Q E' t) :
    (∃ z y, Q.seq.Value V.onIdeal z 1 ∧ Detected A ρ (S.level i) (S.product i).two (G.base z y)) ∧
      (∀ w, S.occurrence i w k dense) ∧
      Infinite (Ab (congruence ρ (S.level i) (S.compact_level i)).ker) ∧
      Infinite (congruence ρ (S.level i) (S.compact_level i)).ker := by
  exact hamilton_from_product dense cen (Operators.InitialGeometry.initial J₀) G

end HamiltonSplit
end
end ACSP.Arithmetic
