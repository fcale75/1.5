import ACSP.HamiltonLocalProduct
import ACSP.HamiltonIndefinite
import ACSP.OddIsometryForm

/-!
# Theorem A on the original Hermitian space

The norm theorem puts the form into an orthogonal basis, with the
given negative vector first. The geometric input is on this diagonal
model. The cohomology and the congruence kernels in the conclusion
belong to the isometry group of the original form.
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
local notation "δ" => FiniteIsometries.diagonal B (sig.diagonal m)
local notation "ρ" => isometryDiagonal sig norm dim

omit [FiniteDimensional D W₀] in
include norm in
theorem form_dense : DenseRange δ := by
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  exact (FiniteIsometries.strong_indefinite (d := sig.diagonal m)
    (i := Sum.inl 0) (j := Sum.inl 1) norm neg pos).dense

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian (sig.diagonal m)).group} {S : Choices B (sig.diagonal m)} {i : Fin 3 ⊕ Fin m}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {Ω : PolarizationDuality k R} {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'} {P : UniversalTheta Ω C C'}

variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {E' : Evaluation k M W} {t : M →ₗ[k] M}

variable [CharP k 2] [IsAlgClosed k]


set_option maxHeartbeats 2600000 in
theorem hamilton_form {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (fg : Generated ρ)
    (T₀ : TateData T₁ A S i) (ranks : T₁.Ranks)
    (J₀ : Operators.Geometry A S (T₁.level 1).space P J)
    (G : ExternalProduct (T₀.action (form_dense (m := m) sig norm) J₀.basis).isogenies.operators
      D₁ Q E' t (T₁.level 1).space) :
    HamiltonAt S i v ρ k := by
  have original : (ρ).comp (sig.coordinates norm dim).toMonoidHom = δ := by
    ext g : 1
    change (δ) ((sig.coordinates norm dim).symm ((sig.coordinates norm dim) g)) = (δ) g
    rw [MulEquiv.symm_apply_apply]
  have gen : Generated δ := original ▸ Generated.coordinates ρ (sig.coordinates norm dim) fg
  have : Group.FG (Arithmetic.lattice δ (S.level i)) :=
    Generated.fg _ _ (S.compact_level i) gen
  have dense := form_dense (m := m) sig norm
  have hit := hamilton_local_tate dense T₀ ranks J₀ G
  apply at_place_in_coordinates (sig.coordinates norm dim).symm dense hit
  apply result_of_fixed (sig.coordinates norm dim).symm norm dense
  intro fixed
  obtain ⟨_,_,occ,inf,_⟩ := hamilton_from_tate dense fixed T₀ ranks J₀ G
  exact in_coordinates (sig.coordinates norm dim).symm dense occ inf

end HamiltonSplit
end
end ACSP.Arithmetic
