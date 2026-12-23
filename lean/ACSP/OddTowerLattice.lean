import ACSP.HamiltonFullGeneration
import ACSP.DiagonalSignature

/-! # Finite generation for the diagonal Hamilton group in arbitrary dimension -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter OddDivision
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D} {I : Type} [Fintype I] [DecidableEq I] {d : Fin 3 ⊕ I → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
local notation "Q₀" => IsometryFactors.actions (factors B d) (standard B d)
local notation "δ₀" => diagonal B d

open Module Inversion.Index RealIsometries
set_option maxHeartbeats 1900000

theorem ambient_generated (ha : B.a = -1) (hb : B.b = -1)
    (neg : σ (d (.inl 0)).val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν (d (.inl 0)).val)
    (pos : ∀ i, i ≠ .inl 0 → d i = 1) : Generated (δ₀) := by
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have rest (ν : F →+* ℝ) (i : Fin 3 ⊕ I) (ne : i ≠ .inl 0) : 0 < ν (d i).val := by
    simp [pos i ne]
  have allpos (ν : F →+* ℝ) (ne : ν ≠ σ) (i : Fin 3 ⊕ I) : 0 < ν (d i).val := by
    by_cases e : i = .inl 0
    · subst i; exact other ν ne
    exact rest ν i e
  let b := integralBasis F
  obtain ⟨s,hs⟩ := (real_bijective b).surjective σ
  by_cases degree : finrank ℚ F = 1
  · have card : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = 1 :=
      (finrank_eq_card_basis b).symm.trans degree
    have : Subsingleton (Free.ChooseBasisIndex ℤ (𝓞 F)) :=
      Fintype.card_le_one_iff_subsingleton.mp card.le
    let i : Fin 3 ⊕ I := .inl 0
    let τ := real b s
    have neg' : τ (d i).val < 0 := by rw [show τ = σ from hs]; exact neg
    have pos := rest τ
    apply IntegralRows.generated_of_slices B _ d s i ha hb degree neg' pos
    intro r hr x _ xx
    let : Unique (F →+* ℝ) := {
      default := τ
      uniq := fun ν => by
        obtain ⟨t,rfl⟩ := (real_bijective b).surjective ν
        exact congrArg (real b) (Subsingleton.elim t s) }
    let e := Homeomorph.piUnique (RealIsometries.points B d)
    let S := {g : RealIsometries.points B d τ |
      RealIsometries.norm (B.localModel τ) (LocalIsometry.act g x i) = r}
    change IsPreconnected (e ⁻¹' S)
    apply e.isInducing.isPreconnected_image.mp
    rw [Set.image_preimage_eq _ e.surjective]
    exact RealIsometries.horosphere (B.localModel τ) (localDiagonal d τ) i (hd τ).1 (hd τ).2
      pos r hr x xx
  have ht : 1 < finrank ℚ F := by have := finrank_pos (R := ℚ) (M := F); omega
  have card : 1 < Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) :=
    (finrank_eq_card_basis b) ▸ ht
  have := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨t,nt⟩ := exists_ne s
  have ne : real b t ≠ σ := by rw [← hs]; exact (real_bijective b).injective.ne nt
  have sig := diagonal_signature (B := B) (d := d) hd (.inl 0) neg (rest σ) allpos
  have sc (ν : F →+* ℝ) : SimplyConnectedSpace (RealIsometries.points B d ν) := by
    by_cases e : ν = σ
    · subst ν
      exact one_negative_group (B.localModel σ) (localDiagonal d σ)
        (hd σ).1 (hd σ).2 (.inl 0) neg (rest σ)
    exact definite_group (B.localModel ν) (localDiagonal d ν)
      (hd ν).1 (hd ν).2 (allpos ν e)
  have : SimplyConnectedSpace (full B d) := simply_connected_pi
  apply IntegralRows.anisotropic_generated B _ d ha hb inferInstance
  intro x nx hx
  have h := sig.2.2.2 (real b t) ne x nx 0 (hx.trans (map_zero _).symm)
  rw [map_zero] at h
  exact lt_irrefl _ h

end
end ACSP.Arithmetic.FiniteIsometries
