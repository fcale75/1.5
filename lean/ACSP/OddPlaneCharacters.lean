import ACSP.CentralOddPlane
import ACSP.FiniteIsometryPerfect
import ACSP.SurfaceB
import ACSP.OddSurface
import ACSP.PlaneRows

/-!
# The odd ramification argument before transgression

On a plane the conclusion needed for type F₄ is invariance of
every character of the congruence kernel. No computation of the
metaplectic kernel of the plane is needed.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Kernel Cayley.Double
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fˣ} {σ : F →+* ℝ}

local notation "N" => FiniteIsometries.groups B (rowWeights d)
local notation "S" => FiniteIsometries.factors B (rowWeights d)
local notation "s" => FiniteIsometries.standard B (rowWeights d)
local notation "δ" => FiniteIsometries.diagonal B (rowWeights d)
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

variable [IsTotallyReal F] (d σ)

/-- Use the spectral conclusion for ternary forms. Rational similarity
reduces this to a single form over the given CM field. Over the rationals
one can also use the standard quasi-split form directly. -/
def PlaneVanishing (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ) : Prop :=
  Picard.UnitaryVanishing a σ ∨ (Subsingleton (F →+* ℝ) ∧ Picard.BallVanishing a)

structure OddPlaneInput (r : RamifiedPrime B)
    (norm : B.NormTheorem) : Prop where
  higher : ∀ v, CentralAway δ v
  surfaces : PlaneVanishing B.a σ
  classical : ∃ Δ : (r.model.coordinates
    (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))
    ((S).actions s) ((S).plane_standard s)).Definite,
      PlaneCoordinates.ClassicalForms Δ

variable {d σ} [CharZero D]

set_option maxHeartbeats 1600000 in
theorem odd_plane_characters {r : RamifiedPrime B} {norm : B.NormTheorem}
    (hd : B.definite) (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val)
    (h : OddPlaneInput d σ r norm) (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    DenseRange δ ∧ ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters δ U k := by
  have sig := diagonal_signature (d := rowWeights d) hd 0 neg
    (by
      intro i ne
      fin_cases i
      · exact (ne rfl).elim
      · change 0 < σ 1
        simp
      · change 0 < σ 1
        simp)
    (by
      intro ν ne i
      fin_cases i
      · exact other ν ne
      · change 0 < ν 1
        simp
      · change 0 < ν 1
        simp)
  have pos : 0 < σ ((rowWeights d) 1).val := by
    change 0 < σ 1
    simp
  have plane := FiniteIsometries.strong_indefinite (d := rowWeights d)
    (i := 0) (j := 1) norm neg pos
  have pair := FiniteIsometries.strong_indefinite (d := firstTwo (rowWeights d))
    (i := 0) (j := 1) norm neg pos
  have unitary := FiniteIsometries.frame_approximation hd sig
  have strong : ((S).actions s).SplitStrong :=
    ⟨(S).strong_stabilizer_of_dense s pair.dense,unitary⟩
  have surf : ((S).actions s).Surfaces := by
    rcases h.surfaces with general | ⟨one,ball⟩
    · exact AmbientPlane.LocalActions.surfaces ((S).plane_standard s)
        (general.surface hd sig)
    obtain ⟨Y,v⟩ := ball.quotient B.a (fun ν => (hd ν).1)
    exact ((v.betti B.a).surface B.a).surfaces hd (normForms_of_one_place σ (hd σ).1)
      sig ((S).plane_standard s)
  obtain ⟨Δ,forms⟩ := h.classical
  have : Group.IsPerfect (r.ramified.group (rowWeights d)) :=
    (r.structure_at norm _).1
  have : IsSimpleGroup (r.ramified.group (rowWeights d) ⧸
      Subgroup.center (r.ramified.group (rowWeights d))) := (r.structure_at norm _).2
  have J := PlaneCoordinates.adelic_of_centrality hd strong surf forms cp plane.dense
    (FiniteIsometries.dense_commutator B (rowWeights d) norm) h.higher
  exact ⟨plane.dense,J.vanish cp plane.dense rfl rfl hd norm⟩

end
end ACSP.Arithmetic
