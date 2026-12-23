import ACSP.DihedralSignatureArithmetic

/-! # The summand lemma for the character pulled back from the trace group

The two levels are arbitrary. The pullback equals the given generator
on the original kernel and takes value minus one on every summand.
-/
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
open Kernel

theorem trace_summand [IsTotallyReal F] [CharZero D] (defi : B.definite) (defR : R.definite)
    (away : ∀ᶠ v in Filter.cofinite, AtOdd.degreeOne v →
      TrivialAway (FiniteIsometries.diagonal B (sig.diagonal m)) v)
    (awayR : ∀ᶠ v in Filter.cofinite, AtOdd.degreeOne v →
      TrivialAway (FiniteIsometries.diagonal R (s.diagonal n)) v)
    {U : OpenSubgroup (G).H} {W : OpenSubgroup (A).H}
    (cp : IsCompact (U : Set (G).H)) (cw : IsCompact (W : Set (A).H))
    (d : CircleGenerator (GroupOf (δ) U) (p (δ) U).ker)
    (e : CircleGenerator (GroupOf (τ) W) (p (τ) W).ker) :
    ∃ (η : (G).H →* (A).H) (z : ArithmeticLift (δ) U (τ) W η),
      IsClosedEmbedding η ∧
      (∀ g, z.F (j (δ) U g) = j (τ) W (auxiliary M H compat g)) ∧
      (∀ c, e.sign (z.onKer c) = d.sign c) ∧
      ∀ L, RationalSpace H σ L →
        ∃ c ∈ subspaceKernel H (δ) U L, e.sign (z.onKer c) = -1 := by
  obtain ⟨dense,perf⟩ := signature_arithmetic sig norm dim defi
  obtain ⟨full,perfR⟩ := signature_arithmetic s law size defR
  have : SecondCountableTopology (A).H := FiniteIsometries.second R (s.diagonal n) W cw
  obtain ⟨η,cl,rat,plane⟩ := trace_away M compat sig norm dim s law size awayR
  obtain ⟨z,hz⟩ := ArithmeticLift.exists_over cp cw full cl.continuous rat
  have same := (z.restrict_sign d e cp dense cw full plane).1
  refine ⟨η,z,cl,hz,same,?_⟩
  obtain ⟨q,hq,_,_,x,hx⟩ := (unbounded_of_degree_one B away).one 2
  have sign := summand_sign sig norm dim defi dense cp d x
    (hx.in_coordinates (sig.coordinates norm dim).symm)
  intro L hL
  obtain ⟨c,hc,neg⟩ := sign L hL
  exact ⟨c,hc,(same c).trans neg⟩

end
end ACSP.Arithmetic.Dihedral
