import ACSP.TwoDecomposition

/-!
# From a regular character of GL₂ to a principal series

At depth 2m+1 the given vector is an eigenvector for every integral
matrix direction. The averaging argument uses the larger subgroup
at depth m+1. The witness for evaluation can then be taken for the
original vector.
-/
namespace ACSP.Picard.GLTwo
open Matrix Filter Topology Weil
open scoped Matrix
noncomputable section

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {O : Subring F} {p m : ℕ} [Fact p.Prime] {r : O →+* ZMod p}
    {φ : ZMod p → Kˣ} {d : Fin 2 → ZMod p} {ρ : GL (Fin 2) F →* V ≃ₗ[K] V} {x : V}

def Layer (m : ℕ) (r : O →+* ZMod p) (φ : ZMod p → Kˣ)
    (d : Fin 2 → ZMod p) (ρ : GL (Fin 2) F →* V ≃ₗ[K] V) (x : V) : Prop :=
  ∀ (h : GL (Fin 2) F) X, h.val = entry ((p:O)^(2*m+1)) X →
    ρ h x = (φ (trace (diagonal d * r.mapMatrix X)) : K) • x

theorem highest (good : InvertibleLevel ((p:O)^(m+1))) (act : Layer m r φ d ρ x) :
    (blocks _ good).Highest (π := (p:O)) (q := m) φ r ρ x (fun _ => d) := by
  intro i X
  apply act _ X
  let D := blocks _ good
  change D.matrix i (D.block i ((p:O)^m • X)).val = _
  rw [D.at_block,entry,entry,← mul_smul,← pow_add,show m+1+m = 2*m+1 by omega]

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [CompactSpace O]
    [TotallyDisconnectedSpace F] [IsAlgClosed K] [CharZero K] {ψ : F → Kˣ}

abbrev Series (O : Subring F) (ρ : GL (Fin 2) F →* V ≃ₗ[K] V) (x : V) :=
  Induced ρ (upperOnes (Fin 2) F) diagGL (Set.range (integral O)) x

theorem series (H : Conductor (p:O) r ψ φ) (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (lim : Tendsto (fun n : ℕ => (p:F)^n) atTop (𝓝 0))
    {S : Set Fˣ} (cp : IsCompact S) (one : 1 ∈ S) (gen : Submonoid.closure S = ⊤)
    (sm : ∀ v, IsLocallyConstant (fun g => ρ g v))
    (irr : ∀ W, Stable ρ W → W ≠ ⊥ → W = ⊤)
    (nx : x ≠ 0) (reg : Function.Injective d) (act : Layer m r φ d ρ x) :
    Nonempty (Series O ρ x) := by
  let good : InvertibleLevel ((p:O)^(m+1)) := H.principal_unit m
  have _ := compact good
  have _ := disconnected good
  let π : Fˣ := Units.mk0 (p:F) (by simpa only [Subring.coe_natCast] using H.nz)
  obtain ⟨w,nw,surv⟩ := (blocks _ good).regular_jacquet H (orders good) sm val
    (unipotent good) (contract π lim good (H.nonzero_level m) (integral_near_zero val))
    nx (fun _ => reg) (highest good act)
  obtain ⟨R,cr,gr⟩ := generators cp one gen
  obtain ⟨A⟩ := principal_series ρ (upperOnes (Fin 2) F) diagGL
    (fun t _ => upper_normal t) diag_cont cr gr integral_compact (decomposition val)
    sm irr w nw surv
  exact A.at_vector (decomposition val) nx

end
end ACSP.Picard.GLTwo
