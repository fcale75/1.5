import ACSP.OddTowerRightHermitian
import ACSP.TowerMatching

/-! # Section 4 for right Hermitian forms using transfer only at odd places -/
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

theorem right_odd_matching (sig : H.signature σ) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (fix : ScalarFixed F D) (ham : Hamilton F D)
    (central : TheoremB.arithmeticC F) (spectral : TheoremB.spectralInputs F)
    (atOdd : ∀ (B : QuaternionModel F Dᵐᵒᵖ), B.a = -1 → B.b = -1 →
      ∀ norm : B.NormTheorem,
      MatchingTower (FiniteQuaternions.algebras B norm (FiniteQuaternions.ordinary B))) : oddTowers H σ := by
  have fd : FiniteDimensional Dᵐᵒᵖ W := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le size
  obtain ⟨e⟩ := ham
  let B := (fix.model e).opposite
  have ha : B.a = -1 := rfl
  have hb : B.b = -1 := rfl
  obtain ⟨x,z,s⟩ := (H.signature_left σ).mp sig
  have norm := hamilton_positive_norm ha hb σ
  have transfer := ((atOdd B ha hb norm).epsilon (TheoremB.split_odd_hamilton ha hb)).transfer
  obtain ⟨f,_,iso,act⟩ := s.coordinates_spec norm hm.symm
  refine ⟨fd,m,hm.symm,x,z,s,B,norm,fun v => ?_⟩
  exact in_frame (B := B) (d := s.diagonal m) (H := H.left) (σ := σ)
    (s.coordinates norm hm.symm) f iso act ha hb s.2.1 s.other
    (positive_entries _ _) central spectral transfer v

end
end ACSP.Arithmetic.FiniteIsometries

