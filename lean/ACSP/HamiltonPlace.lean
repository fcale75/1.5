import ACSP.OddMatrixLevel

/-!
# Local hypotheses for the coherent construction

The map base records the coherent class with all local vectors
equal to their integral balls. Rational equivariance is required
only for classes fixed under inversion on the second factor.
-/
namespace ACSP.Arithmetic.OddProduct
open Inversion Filter Topology Kernel Sp Sp.Parameter
attribute [local instance] symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {R G k N Z I J Y : Type} [Group R] [Group G] [Field k]
    [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [TopologicalSpace G] [IsTopologicalGroup G]
    {ρ : R →* G} {U : OpenSubgroup G} {D : Evaluation k N Z} {A : Inversion.Action D R}
    [Fintype I] [DecidableEq I] {P : J → Type} [∀ j, NontriviallyNormedField (P j)]
    {B : OddProduct U I P} {v : J} {V : Inversion.Cover k} {L : V.Square}
    {base : V.H → Y → Z}

structure AtPlace (A : Inversion.Action D R) (ρ : R →* G) (B : OddProduct U I P)
    (L : V.Square) (base : V.H → Y → Z) (v : J) where
  loc : B.Local v
  ι : GroupSp I (P v) →* G
  ct : Continuous ι
  normal : ι.range.Normal
  central : Centrality (p ρ U).ker (p ρ U) ι.range
  ψ : Multiplicative (P v) →* kˣ
  lc : IsLocallyConstant (fun a : P v => ψ (.ofAdd a))
  nt : ∃ t, ψ (.ofAdd t) ≠ 1
  ω : GroupSp I (P v) →* Test k I (P v) ≃ₗ[k] Test k I (P v)
  cov : Covariant lc ω
  W : Weil.Model (P v) (I → P v) ω
  φ : Test k I (P v)
  one : φ.val 0 = 1
  eval : W.val φ = φ.val
  even : ω W.J φ = φ
  spherical : ∀ g : GroupSp I (P v), (∀ a b, g.val a b ∈ B.O v) → ω g φ = φ
  F : V.H → Y → Test k I (P v) →ₗ[k] Z
  common : ∀ z y, F z y φ = base z y
  factor : ∀ z, L.seq.Value V.onIdeal z 1 → ∀ y, A.Factor ρ U ι ω (F z y)
  projection : ∀ z e y, (factor z e y).π = B.π v
  l : ℕ
  decay : ‖(l:P v)‖ < 1
  nz : (l:k) ≠ 0

omit [Fintype I] [DecidableEq I] in
theorem punctured {Q : Type} [NontriviallyNormedField Q] (i : I) :
    NeBot (𝓝[≠] (0 : I → Q)) := by
  obtain ⟨t,pos,small⟩ := NormedField.exists_norm_lt_one Q
  have h : Tendsto (fun n : ℕ => fun _ : I => t^n) atTop (𝓝[≠] (0 : I → Q)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_pi_nhds.mpr (fun _ => tendsto_pow_atTop_nhds_zero_of_norm_lt_one small),?_⟩
    exact Eventually.of_forall fun n e => pow_ne_zero n (norm_pos_iff.mp pos) (congrFun e i)
  exact h.neBot

namespace AtPlace
variable (H : AtPlace A ρ B L base v)

theorem commute [CharP k 2] : ∀ h ∈ H.ι.range, ∀ u ∈ outside U (B.w v), Commute h u := by
  rintro _ ⟨h,rfl⟩ u hu
  obtain ⟨z,e,_⟩ := L.witness
  exact (H.factor z e 0).commute h u (by rw [H.projection]; exact B.fixed_outside v hu)

variable [CharP k 2] [T2Space G] [TotallyDisconnectedSpace G] [Group.FG (lattice ρ U)]
    [∀ j, IsUltrametricDist (P j)] [∀ j, ProperSpace (P j)] [∀ j, CharZero (P j)]

def result (cp : IsCompact (U : Set G)) (dense : DenseRange ρ) : Prop :=
  Occurs (ι := H.ι) H.loc.levels cp dense (B.continuous_w v H.loc.cont) (B.onto_w v)
    H.commute k

theorem embedding (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    {z : V.H} {y : Y} (e : L.seq.Value V.onIdeal z 1)
    (det : Detected A ρ U B.two (base z y)) : H.result cp dense := by
  have := H.normal
  have : NeBot (𝓝[≠] (0 : I → P v)) := punctured B.axis
  exact from_coherent H.loc.levels cp dense (B.continuous_w v H.loc.cont) (B.onto_w v)
    (H.factor z e y) (by rw [H.projection]; exact B.fixed_outside v) H.W H.central
    H.eval H.one H.even (B.two_le v) (H.common z y) det H.cov H.nt H.decay H.nz

end AtPlace
end
end ACSP.Arithmetic.OddProduct
