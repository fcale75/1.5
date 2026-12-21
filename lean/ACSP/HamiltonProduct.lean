import ACSP.FiniteIsometryPerfect
import ACSP.InvertedKernel
import ACSP.ExternalProduct
import ACSP.ConductorScaling

/-!
# Hamilton isometries and the product of a section with the inversion class

The geometric inputs refer to the initial theta group, odd translations,
and restriction to the complementary factor. The class, auxiliary
translation and evaluation at the reflection are obtained in the proof.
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

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}


variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {H : Operators A S i} {E' : Evaluation k M W} {t : M →ₗ[k] M}

/-- The part of Proposition 3.1 used to detect the odd Weil representations. -/
def Choices.fixedAtOdd (S : Choices B d) (i : I) : Prop :=
  ∀ w : OddPlace F, Centrality (p ρ (S.level i)).ker (p ρ (S.level i))
    ((L).factor w.val).incl.range

theorem Choices.fixed_of_central [Nontrivial I] (S : Choices B d) (i : I)
    (norm : B.NormTheorem) (dense : DenseRange ρ)
    (central : ∀ w : OddPlace F, CentralAway ρ w.val) : S.fixedAtOdd i := by
  intro w
  have := FiniteIsometries.perfect_at B d norm w.val
  exact (central w).centrality _ _ _ (S.compact_level i) dense
    (FiniteIsometries.dense_commutator B d norm)

variable [CharP k 2] [IsAlgClosed k]

set_option maxHeartbeats 1600000 in
theorem hamilton_from_product [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ)
    (cen : S.fixedAtOdd i)
    (J : H.Initial) (G : ExternalProduct H D₁ Q E' t) :
    (∃ z y, Q.seq.Value V.onIdeal z 1 ∧ Detected A ρ (S.level i) (S.product i).two (G.base z y)) ∧
      (∀ w, S.occurrence i w k dense) ∧
      Infinite (Ab (congruence ρ (S.level i) (S.compact_level i)).ker) ∧
      Infinite (congruence ρ (S.level i) (S.compact_level i)).ker := by
  let f : Pull E E (A.middle H.pointAt).toLinearMap (A.middle H.pointAt).toLinearMap :=
    ⟨LinearMap.id,LinearMap.id,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact hamilton_isometries (base := G.base) dense cen H J G.integral
    (fun _ e _ => G.invariant e _) f G.translates v v.fraction G.plus G.minus

omit [IsAlgClosed k] in
theorem weil_at_odd_place (i : I) (w : OddPlace F)
    {R : Type} [CommRing R] [IsDomain R] (σ : R →+* k) (χ : Multiplicative (FieldAt w) →* Rˣ)
    (smooth : IsLocallyConstant (fun x : FieldAt w => χ (.ofAdd x)))
    (nt : ∃ x, χ (.ofAdd x) ≠ 1) :
    ∃! ν : GroupSp I (FieldAt w) →* Test k I (FieldAt w) ≃ₗ[k] Test k I (FieldAt w),
      Covariant (reduce_lc σ smooth) ν ∧ ∀ f, IsLocallyConstant (fun g => ν g f) :=
  weil_of_character i (O := ringAt w)
    (fun x => show Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1 from Valued.toNormedField.norm_le_one_iff.symm) (Valued.isOpen_integer _)
    (half w.val w.property) (reduce_lc σ smooth) (reduce_ne σ w.decay (w.nonzero k) smooth nt)

end HamiltonSplit
end
end ACSP.Arithmetic
