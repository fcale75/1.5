import ACSP.DihedralLocalImage
import ACSP.DihedralTraceAdeles

/-! # The trace identity for the inclusion with an extra quaternionic line -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Hermitian.Trace Module FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F E D V : Type} [Field F] [NumberField F] [DivisionRing E] [StarRing E]
    [Algebra F E] [DivisionRing D] [StarRing D] [Algebra ℚ D] [AddCommGroup V]
    [Module E V] [Module D V]
    {R : QuaternionModel ℚ D} {B : QuaternionModel F E} {H : Form E V}
    (M : BaseChange R B) (compat : ∀ (x : D) (y : V), x • y = embed M x • y)
    {m n : ℕ}
    (f : ((Fin 3 ⊕ Fin m) → E) ≃ₗ[E] V)
    (q : ((Fin 3 ⊕ Fin n) → D) ≃ₗ[D] (V × D))

open Picard.Sim.Away.Local Sp
set_option maxHeartbeats 850000

include compat in
theorem trace_projection_linear (a : D) (z) :
    traceProjection f q (a • z) = embed M a • traceProjection f q z := by
  change f.symm (q (a • z)).1 = embed M a • f.symm (q z).1
  rw [map_smul, Prod.smul_fst, compat, map_smul]

include compat in
theorem trace_inclusion_linear (a : D) (z) :
    traceInclusion f q (embed M a • z) = a • traceInclusion f q z := by
  change q.symm (f (embed M a • z),0) = a • q.symm (f z,0)
  rw [map_smul, ← compat, ← map_smul q.symm]
  simp

omit [StarRing E] [StarRing D] [Algebra ℚ D] in
theorem trace_projection_inclusion (z) :
    traceProjection f q (traceInclusion f q z) = z := by
  change f.symm (q (q.symm (f z,0))).1 = z
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]

include compat in
theorem trace_embedding_difference {p : ℕ} [Fact p.Prime]
    (d : (Fin 3 ⊕ Fin m) → Fˣ) (a : (Fin 3 ⊕ Fin n) → ℚˣ)
    (x : Place B ℚ_[p]) (y : Place R ℚ_[p])
    (η : (groups B d).H →* (groups R a).H)
    (formula : ∀ z j, finiteEntries R a (η z) j =
        extendEntries (changeEntries B R (traceProjection f q) (traceInclusion f q))
          (finiteEntries B d z) j +
        algebraMap ℚ 𝔸ᶠ[ℚ] (fixedEntries R (traceProjection f q) (traceInclusion f q) j))
    (g : GroupSp (Fin 3 ⊕ Fin m) ℚ_[p]) :
    (localImage B d R a x y η g).val.trace - (1 : GroupSp (Fin 3 ⊕ Fin n) ℚ_[p]).val.trace =
      g.val.trace - (1 : GroupSp (Fin 3 ⊕ Fin m) ℚ_[p]).val.trace :=
  localImage_trace B d R a (traceProjection f q) (traceInclusion f q) x y η M
    (trace_projection_linear M compat f q) (trace_inclusion_linear M compat f q)
    (trace_projection_inclusion f q)
    (fun j => algebraMap ℚ 𝔸ᶠ[ℚ] (fixedEntries R (traceProjection f q) (traceInclusion f q) j))
    formula g

end
end ACSP.Arithmetic.Dihedral
