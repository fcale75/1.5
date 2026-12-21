import ACSP.HamiltonTheta
import ACSP.HamiltonTateRanks
import ACSP.TateOrthogonal

/-! # The Hamilton case from finite theta groups and geometry on the first level -/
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

variable {J' : Type} [Preorder J'] [IsDirectedOrder J']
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
private theorem hamilton_from_first [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ)
    (cen : S.fixedAtOdd i)
    (H : Operators A S i) {first : Submodule k Z} (e : H.initial = first)
    (J₀ : Operators.Geometry A S first P J)
    (G : ExternalProduct H D₁ Q E' t first) :
    (∀ g : A.Δ, (ρ) g.val ∈ S.box.level →
      ∀ z ∈ first, A.classes g z = z) ∧
    (∃ z y, Q.seq.Value V.onIdeal z 1 ∧ G.base z y ∈ first ∧
      Detected A ρ (S.level i) (S.product i).two (G.base z y)) ∧
      (∀ w, S.occurrence i w k dense) ∧
      Infinite (Ab (congruence ρ (S.level i) (S.compact_level i)).ker) ∧
      Infinite (congruence ρ (S.level i) (S.compact_level i)).ker := by
  subst first
  obtain ⟨⟨z,y,hz,hy⟩,occ⟩ := hamilton_from_theta dense cen J₀ G
  exact ⟨Operators.InitialGeometry.trivial J₀,⟨z,y,hz,G.integral _ _,hy⟩,occ⟩

set_option maxHeartbeats 1600000 in
theorem hamilton_from_isogenies [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ)
    (cen : S.fixedAtOdd i)
    (T₀ : Isogenies A S i J') {o : J'} (des : T₀.Descent o)
    (J₀ : Operators.Geometry A S (T₀.tower.level o).space P J)
    (G : ExternalProduct T₀.operators D₁ Q E' t (T₀.tower.level o).space) :
    (∀ g : A.Δ, (ρ) g.val ∈ S.box.level →
      ∀ z ∈ (T₀.tower.level o).space, A.classes g z = z) ∧
    (∃ z y, Q.seq.Value V.onIdeal z 1 ∧ G.base z y ∈ (T₀.tower.level o).space ∧
      Detected A ρ (S.level i) (S.product i).two (G.base z y)) ∧
      (∀ w, S.occurrence i w k dense) ∧
      Infinite (Ab (congruence ρ (S.level i) (S.compact_level i)).ker) ∧
      Infinite (congruence ρ (S.level i) (S.compact_level i)).ker := by
  exact hamilton_from_first dense cen T₀.operators (T₀.initial_eq des) J₀ G

set_option maxHeartbeats 1600000 in
theorem hamilton_from_tate {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F I k Z X₀} [Group.FG (Arithmetic.lattice ρ (S.level i))]
    (dense : DenseRange ρ)
    (cen : S.fixedAtOdd i)
    (T₀ : TateData T₁ A S i) (ranks : T₁.Ranks)
    (J₀ : Operators.Geometry A S (T₁.level 1).space P J)
    (G : ExternalProduct (T₀.action dense J₀.basis).isogenies.operators D₁ Q E' t (T₁.level 1).space) :
    (∀ g : A.Δ, (ρ) g.val ∈ S.box.level →
      ∀ z ∈ (T₁.level 1).space, A.classes g z = z) ∧
    (∃ z y, Q.seq.Value V.onIdeal z 1 ∧ G.base z y ∈ (T₁.level 1).space ∧
      Detected A ρ (S.level i) (S.product i).two (G.base z y)) ∧
      (∀ w, S.occurrence i w k dense) ∧
      Infinite (Ab (congruence ρ (S.level i) (S.compact_level i)).ker) ∧
      Infinite (congruence ρ (S.level i) (S.compact_level i)).ker := by
  let T₂ := T₀.action dense J₀.basis
  exact hamilton_from_first dense cen T₂.isogenies.operators (T₂.initial_eq ranks) J₀ G

end HamiltonSplit
end
end ACSP.Arithmetic
