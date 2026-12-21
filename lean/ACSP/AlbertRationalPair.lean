import ACSP.AlbertTheorem
import ACSP.AlbertScalarExtension

/-! # A single rational quaternion subalgebra for the approximation argument -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian Filter NumberField IsDedekindDomain Arithmetic
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "J" => space (weights d) S
local notation "Γ" => automorphisms (weights d) S
open scoped LocalAlbert

namespace Fiber
open Arithmetic.AmbientPlane.LocalActions
variable {I : Type} [Fintype I] [DecidableEq I]
    (T : ∀ v : HeightOneSpectrum (𝓞 F), Fiber M v)
    (nd : M.Nondegenerate) (b : Basis I F (space (weights d) S))
local notation "Idx" => Bool × I × I

open Detection Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] Composition.Subplane.ring

variable [IsTotallyReal F] {w z : HeightOneSpectrum (𝓞 F)}
local notation "ρ" => diagonal T nd b
local notation "H" => LocalGroups.H (groups T nd b)



omit [IsTotallyReal F] in
theorem tensor_dense (M : Composition F V) (v : Pl) :
    DenseRange (Composition.Tensor.completed M v).e.ι :=
  Composition.Tensor.image_dense (V := V) (v.adicCompletion F) (v.denseRange_algebraMap F)

set_option maxHeartbeats 950000 in
omit [IsTotallyReal F] in
theorem rational_pair (d : Fˣ) (dim : finrank F V = 8)
    (ani : ∀ x : V, x ≠ 0 → M.norm x ≠ 0)
    (dense : ∀ v, DenseRange (T v).e.ι) :
    ∃ w : Pl, Nonempty (Composition.Subplane M (algebraMap F (w.adicCompletion F))) := by
  obtain ⟨w,z,_,_,_,P,div,⟨W⟩⟩ := auxiliary T d dim ani
  obtain ⟨x,y,h⟩ := W.exists_pair P.model (T w).N
  have op := (T w).N.open_division (T w).N.re_continuous (T w).N.norm_continuous
  obtain ⟨⟨i,j⟩,r⟩ := ((dense w).prodMap (dense w)).exists_mem_open op
    ⟨(W.incl x,W.incl y),h⟩
  have q : (T w).N.division ((T w).e.ι i) ((T w).e.ι j) := r
  obtain ⟨a,c,t⟩ := (T w).e.parameters q
  exact ⟨w,⟨⟨M.generators i j a,a,c,t⟩⟩⟩

end Fiber
end
end ACSP.Cayley.Double
