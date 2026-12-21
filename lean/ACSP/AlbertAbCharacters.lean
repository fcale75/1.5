import ACSP.AlbertPlaneAb

/-! # Character invariance with abelian hypotheses after inversion -/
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

open Detection FiniteIsometries Picard Depth Auxiliary OddDivision Sp
variable [IsTotallyReal F] [CharZero D]

set_option maxHeartbeats 1600000 in
theorem AlbertPlaneAb.characters {r : RamifiedPrime B} {norm : B.NormTheorem}
    (hd : B.definite) (neg : σ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν d.val)
    (h : AlbertPlaneAb d σ r norm) (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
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
  have sep := h.surface.separation neg other
  have van := (sep.fixed neg other).unitary (fun ν => (hd ν).1)
  have surf := AmbientPlane.LocalActions.surfaces ((S).plane_standard s) (van.surface hd sig)
  have forms := (h.moving hd).forms
  have : Group.IsPerfect (r.ramified.group (rowWeights d)) :=
    (r.structure_at norm _).1
  have : IsSimpleGroup (r.ramified.group (rowWeights d) ⧸
      Subgroup.center (r.ramified.group (rowWeights d))) := (r.structure_at norm _).2
  have loc := no_finite_images B (rowWeights d) norm
  have split := h.split.mono (S' := AbelianAway δ) (fun _ i => i.abelian plane.dense loc)
  have vanish := PlaneCoordinates.vanish_unbounded hd norm rfl rfl strong surf forms cp
    plane.dense (dense_commutator B (rowWeights d) norm) (h.division.abelian plane.dense loc) split
  refine ⟨plane.dense,?_⟩
  intro ℓ hp
  have : Fact ℓ.Prime := ⟨hp⟩
  exact ⟨Coeff ℓ,inferInstance,inferInstance,vanish ℓ⟩

end
end ACSP.Arithmetic
