import ACSP.ThetaSections
import ACSP.HamiltonTheta

/-!
# The initial cohomology from the theta group over three rings

The degree formula makes the coordinate algebra finite and
nonzero. The odd isogeny to a power of the curve rules out a
nonzero rational point of its kernel. The level condition on the
abelian variety supplies the symmetries of the theta group.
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


open HamiltonCurve
variable {V M : Type} [Group V] [Group M]
    {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}
    {Y : ThetaBaseChange C C' C''}

structure SectionGeometry (A : Inversion.Action E (B.hermitian d).group) (S : Choices B d)
    (W : Submodule k Z) (Y : ThetaBaseChange C C' C'') (J : Type)
    [Fintype J] [DecidableEq J] (c : ℕ) where
  basis : Basis J k W
  sections : Y.Sections J
  riemann_roch : finrank k W ^ 2 = finrank k R
  action : ∀ (g : A.Δ), (ρ) g.val ∈ S.box.level → ∀ stable : ∀ z ∈ W, A.classes g z ∈ W,
    sections.Action c basis ((A.classes g).toLinearMap.restrict stable)
  minus : inversion B d ∈ A.Δ
  cover : Cover k
  square : cover.Square
  pull : Pull square.seq E cover.onIdeal (A.middle ⟨inversion B d,minus⟩).toLinearMap
  mem : ∀ x, pull.classes x ∈ W

variable {W : Submodule k Z} {c : ℕ} (D₀ : SectionGeometry A S W Y J c)

def SectionGeometry.geometry (same : P.base = Y.pull) : Geometry A S W P J where
  basis := D₀.basis
  theta := D₀.sections.weight same
  riemann_roch := D₀.riemann_roch
  action g h stable := (D₀.action g h stable).symmetry same
  minus := D₀.minus
  cover := D₀.cover
  square := D₀.square
  pull := D₀.pull
  mem := D₀.mem

variable [IsAlgClosed k] [CharP k 2]

omit [CharZero D] in
include D₀ in
theorem SectionGeometry.universal {A₀ I₀ : Type} [AddCommGroup A₀]
    (q : OddIsogeny k I₀ A₀) (ι : (R →ₐ[k] k) ↪ A₀)
    (killed : ∀ x, (2^c : ℕ) • ι x = 0) (perfect : Y.Perfect) :
    ∃ Ω : PolarizationDuality k R, ∃ P : UniversalTheta Ω C C', P.base = Y.pull := by
  have pos : 0 < finrank k R := by
    rw [← D₀.riemann_roch,finrank_eq_card_basis D₀.basis]
    exact pow_pos Fintype.card_pos _
  have : FiniteDimensional k R := Module.finite_of_finrank_pos pos
  have : Nontrivial R := (Module.finrank_pos_iff_of_free k R).mp pos
  obtain ⟨Ω,P,_,_,h⟩ := Y.universal_theta q c ι killed perfect
  exact ⟨Ω,P,h⟩

end Operators
end HamiltonSplit
end
end ACSP.Arithmetic
