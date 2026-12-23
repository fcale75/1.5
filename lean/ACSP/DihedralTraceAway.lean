import ACSP.DihedralTraceDetection
import ACSP.DihedralMetaplecticOrder

/-! # Choosing a common split prime for the two groups -/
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

theorem trace_away
    (away : ∀ᶠ v in Filter.cofinite, AtOdd.degreeOne v →
      TrivialAway (FiniteIsometries.diagonal R (s.diagonal n)) v) :
    ∃ η : (G).H →* (A).H, IsClosedEmbedding η ∧
      (∀ g, (τ) (auxiliary M H compat g) = η ((δ) g)) ∧ PlaneIn (δ) (τ) η ⊤ := by
  obtain ⟨l,hl⟩ := Auxiliary.EmbeddingPrime.eventually_at_embeddings away
  obtain ⟨p,hp,gt,_,_,spl,_,v,_⟩ := B.places 2 l
  obtain ⟨e⟩ : Nonempty (F →ₐ[ℚ] ℚ_[p]) :=
    Fintype.card_pos_iff.mp (by rw [spl.count]; exact Module.finrank_pos)
  let x := v e
  let y : Place R ℚ_[p] :=
    ⟨x.σ.comp (algebraMap ℚ F),x.r,by rw [x.root,M.left]; rfl,x.nr,
      by change x.σ (algebraMap ℚ F R.b) ≠ 0; rw [← M.right]; exact x.nb⟩
  exact trace_detection M compat sig norm dim s law size x y
    ((hl p gt y.σ).in_coordinates (s.coordinates law size).symm)

end
end ACSP.Arithmetic.Dihedral
