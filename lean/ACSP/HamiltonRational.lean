import ACSP.HamiltonFromIsogenies
import ACSP.RationalHyperbolic
import ACSP.FourSquares

/-!
# Theorem A over the rationals

The indices of two coefficients of opposite signs are independent
of the choice of axis used in the involution.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {D I : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel ℚ D} {d : I → ℚˣ}

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : PolarizationDuality k R} {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'} {P : UniversalTheta Ω C C'}

variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace ℚ} {D₁ : Sections (k := k) v X Y U}
    {E' : Evaluation k M W} {t : M →ₗ[k] M}

variable [CharP k 2] [IsAlgClosed k]

variable {i₀ i₁ : I}

set_option maxHeartbeats 2600000 in
theorem hamilton_rational {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels ℚ I k Z X₀} [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (ha : B.a = -1) (hb : B.b = -1)
    (neg : (d i₀).val < 0) (pos : 0 < (d i₁).val)
    (central : ∀ w : OddPlace ℚ, CentralAway ρ w.val)
    (T₀ : TateData T₁ A S i) (ranks : T₁.Ranks)
    (J₀ : Operators.Geometry A S (T₁.level 1).space P J)
    (G : ExternalProduct (T₀.action (FiniteIsometries.strong_of_isotropic
        (FiniteIsometries.opposite (d := d) (i := i₀) (j := i₁) (σ := algebraMap ℚ ℝ)
          (hamilton_norm ha hb) (Rat.cast_lt_zero.mpr neg) (Rat.cast_pos.mpr pos))).dense J₀.basis).isogenies.operators D₁ Q E' t (T₁.level 1).space) :
    (∀ g : A.Δ, (ρ) g.val ∈ S.box.level →
      ∀ z ∈ (T₁.level 1).space, A.classes g z = z) ∧
    (∃ z y, Q.seq.Value V.onIdeal z 1 ∧ G.base z y ∈ (T₁.level 1).space ∧
      Detected A ρ (S.level i) (S.product i).two (G.base z y)) ∧
      (∀ w, S.occurrence i w k (FiniteIsometries.strong_of_isotropic
        (FiniteIsometries.opposite (d := d) (i := i₀) (j := i₁) (σ := algebraMap ℚ ℝ)
          (hamilton_norm ha hb) (Rat.cast_lt_zero.mpr neg) (Rat.cast_pos.mpr pos))).dense) ∧
      Infinite (Ab (congruence ρ (S.level i) (S.compact_level i)).ker) ∧
      Infinite (congruence ρ (S.level i) (S.compact_level i)).ker := by
  have iso := FiniteIsometries.opposite (d := d) (i := i₀) (j := i₁) (σ := algebraMap ℚ ℝ)
    (hamilton_norm ha hb) (Rat.cast_lt_zero.mpr neg) (Rat.cast_pos.mpr pos)
  have dense : DenseRange ρ := (FiniteIsometries.strong_of_isotropic iso).dense
  have : Nontrivial I := ⟨i₀,i₁,by rintro rfl; exact lt_asymm neg pos⟩
  exact hamilton_from_tate dense (S.fixed_of_central i (hamilton_norm ha hb) dense central)
    T₀ ranks J₀ G

end HamiltonSplit
end
end ACSP.Arithmetic
