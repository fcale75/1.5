import ACSP.HamiltonSections
import ACSP.HamiltonForm

/-!
# Theorem A from the action on the line bundle

Use the theta groups over the coordinate algebra of the kernel
and its second and third tensor powers. The isogeny with a power
of the curve supplies the rational point calculation.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

variable {F D W₀ : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup W₀] [Module D W₀] [FiniteDimensional D W₀]
    {B : QuaternionModel F D} {H : Form D W₀} {σ : F →+* ℝ} {e : W₀} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (norm : B.NormTheorem) (dim : 3 + m = finrank D W₀)
local notation "ρ" => isometryDiagonal sig norm dim

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian (sig.diagonal m)).group} {S : Choices B (sig.diagonal m)} {i : Fin 3 ⊕ Fin m}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'}
    {T' K' : Type} [Group T'] [Group K'] {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) T' K'}
    {Y₀ : ThetaBaseChange C C' C''} {c : ℕ}

variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {E' : Evaluation k M W} {t : M →ₗ[k] M}

variable [CharP k 2] [IsAlgClosed k]


set_option maxHeartbeats 2600000 in
theorem hamilton_sections {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (fg : Generated ρ)
    (T₀ : TateData T₁ A S i) (ranks : T₁.Ranks)
    {A₀ I₀ : Type} [AddCommGroup A₀] (q : HamiltonCurve.OddIsogeny k I₀ A₀)
    (ι : (R →ₐ[k] k) ↪ A₀) (killed : ∀ x, (2^c : ℕ) • ι x = 0)
    (perfect : Y₀.Perfect)
    (J₀ : Operators.SectionGeometry A S (T₁.level 1).space Y₀ J c)
    (G : ExternalProduct (T₀.action (form_dense (m := m) sig norm) J₀.basis).isogenies.operators
      D₁ Q E' t (T₁.level 1).space) :
    HamiltonAt S i v ρ k := by
  obtain ⟨Ω,P,same⟩ := J₀.universal q ι killed perfect
  exact hamilton_form sig norm dim fg T₀ ranks (J₀.geometry same) G

end HamiltonSplit
end
end ACSP.Arithmetic
