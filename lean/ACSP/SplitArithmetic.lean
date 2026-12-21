import ACSP.AxisSetup
import ACSP.LocalInvariants

/-!
# The inputs for a plane split away from two

The cohomological input concerns special unitary groups attached to
orthogonal frames. The two prime positions, the first rank exclusion
and the maps on congruence kernels are supplied by the proofs.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {ρ : (B.hermitian d).group →* G}
    {U : OpenSubgroup G} {ℓ : ℕ} [Fact ℓ.Prime]
open NumberField ClassSet

def SplitArithmetic (ρ : (B.hermitian d).group →* G) (U : OpenSubgroup G) : Prop :=
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → Nonempty (UnitarySetup ρ U ℓ)) ∧
  ∃ (u : UnitarySetup ρ U 2) (T J : Type) (_ : Group T) (_ : TopologicalSpace T)
    (_ : IsTopologicalGroup T) (P : J → Type) (_ : ∀ r, NontriviallyNormedField (P r))
    (_ : ∀ r, CharZero (P r)) (_ : ∀ r, ProperSpace (P r))
    (_ : ∀ r, TotallyDisconnectedSpace (P r)) (C : Counting J)
    (L : ∀ r, Balls.Local (Coeff 2) T (P r)) (Δ : Subgroup T),
    Nonempty (AxisSetup u L Δ) ∧ CompactClasses Δ ∧ C.Positive Set.univ ∧
    (Balls.HasBall C L Δ → ∀ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal →
      (B.divisionAt v ↔ Odd (localDegree v)))

set_option maxHeartbeats 1000000 in
theorem SplitArithmetic.input [CharZero D] (h : SplitArithmetic ρ U)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (onto : Function.Surjective (p ρ U)) :
    SplitInputs B (p ρ U) onto := by
  constructor
  · intro ℓ hl ne
    obtain ⟨u⟩ := h.1 ℓ ne
    exact ⟨u.first,u.excludes cp dense h₁ h₂ onto⟩
  obtain ⟨u,T,J,g,top,tg,P,normed,zero,proper,td,C,L,Δ,⟨axes⟩,compact,many,localData⟩ := h.2
  exact ⟨u.first,T,J,g,top,tg,P,normed,zero,proper,td,C,L,Δ,u.excludes cp dense h₁ h₂ onto,
    ⟨axes.perpendicular cp dense h₁ h₂ (B.sum_norms hd norm) onto⟩,compact,many,localData⟩

end
end ACSP.Arithmetic
