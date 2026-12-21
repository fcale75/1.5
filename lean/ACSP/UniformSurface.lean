import ACSP.SurfaceBases
import ACSP.SpectralConjugation

/-!
# One adelic comparison for all depths and all bases

It suffices to supply the spectral comparison for the original
coordinate map. Changing the basis is an isomorphism of the
cohomology representations.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology Hermitian Hermitian.QuaternionModel NumberField Arithmetic
open scoped Matrix
noncomputable section
variable {F D A I k : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group A] [TopologicalSpace A] [Field k] {t q : ℕ} [Fact t.Prime]
    {Q : QuaternionModel F D} {u : Fin 3 → Fˣ} (z : Q.PlaneFrame u)
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition
local instance : NumberField E := NumberField.of_module_finite F E

open Sp
variable {d : specialGroup z →* A} {w : Split ℚ_[t] I →* A}

set_option maxHeartbeats 700000 in
theorem AdelicSurface.uniform (S : AdelicSurface z k d w 0 (fun _ => 1))
    (i : I) (q : ℕ) (Y : I → Mat ℚ_[t]) : Nonempty (AdelicSurface z k d w q Y) := by
  obtain @⟨H,gram,σ,C,T,_,_,_,_,_,δ,sq,split,K,integ,cov,cp,spec⟩ := S
  let C' := fun i => (asUnit (Y i))⁻¹ * C i
  have eq (x : Pairs E) : atSplit σ C' x = MulAut.conj (basisChange Y) (atSplit σ C x) :=
    basisChange_rational Y σ C x
  refine ⟨{
    H := H, gram := gram, σ := σ, C := C', T := T, δ := δ, square := sq.change eq,
    split := split.change Y eq, K := K, integral := integ, covers := cov,
    compact := cp, spectral := ?_ }⟩
  intro U le
  obtain ⟨s⟩ := spec U le
  refine Cosets.spectral_conjugate s (Cosets.free_split _ _ _ _ i) (basisChange Y) ?_
  intro x
  rw [eq,MulAut.conj_apply,inv_mul_cancel_right]

end
end ACSP.Picard.Sim
