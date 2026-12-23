import ACSP.DihedralAdelicChange
import ACSP.DihedralTraceConstruction
import ACSP.OddIsometryForm
import ACSP.IndefiniteStrong

/-! # Closed embedding on finite adeles for the trace form with an extra line -/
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
    [FiniteDimensional E V] [FiniteDimensional D (V × D)] [CharZero E]
    {σ : F →+* ℝ} {w : V} {a : F} {b : ℚ} {t : V × D} {m n : ℕ}
    (sig : Signature H σ w a) (norm : B.NormTheorem) (dim : 3 + m = finrank E V)
    (s : Signature (traced M H compat).addedLine (algebraMap ℚ ℝ) t b)
    (law : R.NormTheorem) (size : 3 + n = finrank D (V × D))
    (f : ((Fin 3 ⊕ Fin m) → E) ≃ₗ[E] V)
    (q : ((Fin 3 ⊕ Fin n) → D) ≃ₗ[D] (V × D))
local notation "δ" => isometryDiagonal sig norm dim
local notation "τ" => isometryDiagonal s law size
local notation "G" => groups B (sig.diagonal m)
local notation "A" => groups R (s.diagonal n)
set_option maxHeartbeats 1900000

def traceProjection : ((Fin 3 ⊕ Fin n) → D) →+ ((Fin 3 ⊕ Fin m) → E) where
  toFun y := f.symm (q y).1
  map_zero' := by simp
  map_add' x y := by simp

def traceInclusion : ((Fin 3 ⊕ Fin m) → E) →+ ((Fin 3 ⊕ Fin n) → D) where
  toFun x := q.symm (f x,0)
  map_zero' := by simp
  map_add' x y := by
    change q.symm (f (x+y),0) = q.symm (f x,0) + q.symm (f y,0)
    rw [← map_add,map_add]
    simp

theorem trace_adelic
    (hf : ∀ g x, (sig.coordinates norm dim g).val (f x) = f (g.val x))
    (hq : ∀ g y, (s.coordinates law size g).val (q y) = q (g.val y)) :
    ∃ η : (G).H →* (A).H, IsClosedEmbedding η ∧
      (∀ g, (τ) (auxiliary M H compat g) = η ((δ) g)) ∧
      ∀ z j, finiteEntries R (s.diagonal n) (η z) j =
        extendEntries (changeEntries B R (traceProjection f q) (traceInclusion f q))
          (finiteEntries B (sig.diagonal m) z) j +
        algebraMap ℚ 𝔸ᶠ[ℚ] (fixedEntries R (traceProjection f q) (traceInclusion f q) j) := by
  let e := sig.coordinates norm dim
  let r := s.coordinates law size
  let π := r.symm.toMonoidHom.comp ((auxiliary M H compat).comp e.toMonoidHom)
  have proj (x) : traceProjection f q (traceInclusion f q x) = x := by
    change f.symm (q (q.symm (f x,0))).1 = x
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  have act (g) (y) : (π g).val y =
      traceInclusion f q (g.val (traceProjection f q y)) +
        (y - traceInclusion f q (traceProjection f q y)) := by
    apply q.injective
    have eq : s.coordinates law size (π g) = auxiliary M H compat (e g) :=
      r.apply_symm_apply _
    rw [← hq,eq,auxiliary_apply,map_add,map_sub]
    have inc (x) : q (traceInclusion f q x) = (f x,0) := q.apply_symm_apply _
    have p : f (traceProjection f q y) = (q y).1 := f.apply_symm_apply _
    rw [inc,inc,p,← hf,p]
    ext <;> simp [e]
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have full := strong_indefinite (d := sig.diagonal m) (i := Sum.inl 0)
    (j := Sum.inl 1) norm neg pos
  obtain ⟨η,cl,rat,formula⟩ := adelic_change B (sig.diagonal m) R (s.diagonal n)
    (traceProjection f q) (traceInclusion f q) π full.dense proj act
  refine ⟨η,cl,fun g => ?_,formula⟩
  change FiniteIsometries.diagonal R (s.diagonal n) (r.symm (auxiliary M H compat g)) =
    η (FiniteIsometries.diagonal B (sig.diagonal m) (e.symm g))
  rw [rat]
  simp only [π,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]

end
end ACSP.Arithmetic.Dihedral
