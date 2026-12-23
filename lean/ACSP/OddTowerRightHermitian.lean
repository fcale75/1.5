import ACSP.OddTowerOriginal

/-! # The odd-place theorem and the three constants for arbitrary right forms

The only external hypotheses are already among those of Theorem B. -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter HamiltonSplit Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open Kernel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable [IsTotallyReal F] {d : Fin 3 ⊕ I → Fˣ}
    {σ : F →+* ℝ} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {A : LocalAlgebras B P}

open Sp.Parameter.Depth


open Module
set_option maxHeartbeats 4200000
variable {W : Type} [AddCommGroup W] [Module Dᵐᵒᵖ W] (H : RightForm D W)

def oddTowers (σ : F →+* ℝ) : Prop :=
  ∃ (_ : FiniteDimensional Dᵐᵒᵖ W) (m : ℕ) (dim : 3 + m = finrank Dᵐᵒᵖ W)
    (x : W) (z : F) (s : Signature H.left σ x z)
    (B : QuaternionModel F Dᵐᵒᵖ) (norm : B.NormTheorem),
    let α := (s.coordinates norm dim).symm
    ∀ v : OddPlace F, ∃ (c : Integral B v.val) (ψ : FieldAt v → (Coeff 2)ˣ)
      (base : Sp.Parameter.Base (ringAt v) ψ) (a : Bool × Bool → (FieldAt v)ˣ),
      PlaneTest.Represents a ∧
      ∀ b : BasisChange (Fin 3 ⊕ Fin m) (FieldAt v),
        rationalSummands (B := B) (d := s.diagonal m) α v c b base a ∧
        originalCounts (B := B) (d := s.diagonal m) (H := H.left) α v c b

theorem right_hermitian (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (parity : TheoremB.ParityInputs F) : oddTowers H σ := by
  have fd : FiniteDimensional Dᵐᵒᵖ W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨e⟩ := ham
  let B := (fix.model e).opposite
  have ha : B.a = -1 := rfl
  have hb : B.b = -1 := rfl
  obtain ⟨x,z,s⟩ := (H.signature_left σ).mp sig
  have hd : B.definite := fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num
  have norm := hamilton_positive_norm ha hb σ
  have transfer := parity.odd_transfer hd (TheoremB.split_odd_hamilton ha hb) norm
  obtain ⟨f,_,iso,act⟩ := s.coordinates_spec norm hm.symm
  refine ⟨fd,m,hm.symm,x,z,s,B,norm,fun v => ?_⟩
  exact in_frame (B := B) (d := s.diagonal m) (H := H.left) (σ := σ)
    (s.coordinates norm hm.symm) f iso act ha hb s.2.1 s.other
    (positive_entries _ _) central spectral transfer v

end
end ACSP.Arithmetic.FiniteIsometries
