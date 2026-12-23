import ACSP.DihedralTracePlane
import ACSP.DihedralTraceLinear

/-! # The trace homomorphism detects the metaplectic class of the auxiliary group -/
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
local notation "δ" => isometryDiagonal sig norm dim
local notation "τ" => isometryDiagonal s law size
local notation "G" => groups B (sig.diagonal m)
local notation "A" => groups R (s.diagonal n)
set_option maxHeartbeats 1900000


attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p]) (y : Place R ℚ_[p])

include x in
theorem trace_detection (away : TrivialAway (τ) y.prime) :
    ∃ η : (G).H →* (A).H, IsClosedEmbedding η ∧
      (∀ g, (τ) (auxiliary M H compat g) = η ((δ) g)) ∧ PlaneIn (δ) (τ) η ⊤ := by
  obtain ⟨f,_,_,hf⟩ := sig.coordinates_spec norm dim
  obtain ⟨q,_,_,hq⟩ := s.coordinates_spec law size
  obtain ⟨η,cl,rat,formula⟩ := trace_adelic M compat sig norm dim s law size f q hf hq
  have neg : σ (sig.diagonal m (Sum.inl 0)).val < 0 := sig.2.1
  have pos : 0 < σ (sig.diagonal m (Sum.inl 1)).val := by
    change 0 < σ 1
    rw [map_one]
    exact zero_lt_one
  have full := strong_indefinite (d := sig.diagonal m) (i := Sum.inl 0)
    (j := Sum.inl 1) norm neg pos
  have dense : DenseRange (δ) :=
    change_dense (FiniteIsometries.diagonal B (sig.diagonal m))
      (sig.coordinates norm dim).symm full.dense
  refine ⟨η,cl,rat,?_⟩
  exact trace_plane B (sig.diagonal m) R (s.diagonal n) (traceProjection f q) (traceInclusion f q)
    M (trace_projection_linear M compat f q) (trace_inclusion_linear M compat f q)
    (trace_projection_inclusion f q) x y (.inl 0) (.inl 0) η cl
    (fun j => algebraMap ℚ 𝔸ᶠ[ℚ] (fixedEntries R (traceProjection f q) (traceInclusion f q) j))
    formula (δ) (τ) dense away

end
end ACSP.Arithmetic.Dihedral
