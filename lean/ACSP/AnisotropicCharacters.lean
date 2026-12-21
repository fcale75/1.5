import ACSP.DetectOnIntegral
import ACSP.RealFrameSignature
import ACSP.QuaternaryEverywhere

/-! # Finiteness of rational characters for anisotropic quaternionic forms -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField Inversion.Index SmallVector
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
local notation "V" => space B I
local notation "u" => embed B I
variable [Fintype I] (d : I → Fˣ)
local notation "X" => RealIsometries.full B d
local notation "C" => changeBasis B I
local notation "P" => pairing B d u
open scoped Classical
local notation "W" => ((T → ℝ) × (T → ℝ))
local notation "f" => motion B I d

variable [DecidableEq I] [Nontrivial I]

theorem anisotropic_finite_characters (hd : B.definite) (norm : B.NormTheorem)
    (dense : DenseRange (FiniteIsometries.diagonal B d))
    (conn : ConnectedSpace X)
    (an : ∀ x, x ≠ 0 → (B.hermitian d).h x x ≠ 0)
    (A : Type) [CommGroup A] [Finite A] : Finite ((B.hermitian d).group →* A) := by
  choose t ht using axes B I
  suffices Group.FG (ShortCover.isometries P) by
    apply finite_by_level dense (FiniteIsometries.dense_commutator B d norm)
      (standardBox B I d).level (lift B d u t ht)
    intro g hg
    rw [range_iff B d u t ht (faithful B I)]
    exact ⟨integral_action B I d g hg,
      integral_action B I d g⁻¹ ((lattice _ _).inv_mem hg)⟩
  obtain ⟨r,hr,h⟩ := minimum B I d
  apply ShortCover.finite_generation P (regular B d u (fun i => axes B I i) (faithful B I))
    f hr (show (0 : ℝ) < 1 from zero_lt_one) _ (fun g => (volume B I d hd g).le)
    _ (motion_continuous B I d) (stable B I d) (bounded B I d)
  · intro g he
    have hv := volume B I d hd g
    rw [he,abs_zero] at hv
    exact zero_ne_one hv
  intro g z nz
  exact h g z (an _ ((map_ne_zero_iff u (faithful B I)).mpr nz))

section
variable [CharZero D] {d : Fˣ} {σ : F →+* ℝ}

theorem binary_finite_characters (hd : B.definite) (neg : σ d.val < 0)
    (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ d.val)
    (an : ∀ x : Fin 2 → D, x ≠ 0 → (B.hermitian ![d,1]).h x x ≠ 0)
    (A : Type) [CommGroup A] [Finite A] : Finite ((B.hermitian ![d,1]).group →* A) := by
  let b : Fin 2 → Fˣ := ![d,1]
  have sc (τ : F →+* ℝ) : SimplyConnectedSpace (RealIsometries.points B b τ) := by
    let l := localDiagonal b τ
    have other (j : Fin 2) (hj : j ≠ 0) : 0 < (l j).val := by
      have ej : j = 1 := by omega
      rw [ej]
      change 0 < τ 1
      simp
    by_cases e : τ = σ
    · apply RealIsometries.one_negative_group (B.localModel τ) l (hd τ).1 (hd τ).2 0 _ other
      change τ d.val < 0
      rwa [e]
    apply RealIsometries.definite_group (B.localModel τ) l (hd τ).1 (hd τ).2
    intro i
    by_cases z : i = 0
    · rw [z]
      exact pos τ e
    exact other i z
  have : SimplyConnectedSpace (RealIsometries.full B b) := RealIsometries.simply_connected_pi
  let norm := PositiveNorms.model (QuadraticForms.reduced_norm F) hd σ
  have dense := FiniteIsometries.strong_indefinite (d := b) (i := 0) (j := 1)
    norm neg (show 0 < σ 1 by simp)
  exact anisotropic_finite_characters B (Fin 2) b hd norm dense.dense inferInstance an A

end
end
end ACSP.Arithmetic.IntegralRows

