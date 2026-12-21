import ACSP.SplitArithmetic

/-!
# Statement (A) in the proof of Theorem B

A nonzero class determines both the coefficient characteristic and
the quaternion algebra. The odd-place argument needs no input from
the proof at the places above two.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Kernel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {ρ : (B.hermitian d).group →* G} {U : OpenSubgroup G}

def OddInputs (ρ : (B.hermitian d).group →* G) (U : OpenSubgroup G) : Prop :=
  ∃ (K A T : Type) (_ : Field K) (_ : NormedDivisionRing A) (_ : StarRing A)
    (_ : Algebra K A) (_ : CharZero K) (_ : CharZero A)
    (_ : IsUltrametricDist A) (_ : NormedStarGroup A)
    (_ : Group T) (_ : TopologicalSpace T) (r : Ramified B K A)
    (_ : Group.IsPerfect (r.group d))
    (_ : IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))),
    AdelicHypotheses r ρ U T

structure PlaneHypotheses (ρ : (B.hermitian d).group →* G) (U : OpenSubgroup G) : Prop where
  odd : ¬ B.splitAway → OddInputs ρ U
  split : B.splitAway → SplitArithmetic ρ U
  localGlobal : B.Invariants

variable [CharZero D] {ℓ : ℕ} [Fact ℓ.Prime]

set_option maxHeartbeats 650000 in
theorem OddInputs.zero (input : OddInputs ρ U)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (x : X (GroupOf ρ U) (p ρ U).ker (Coeff ℓ)) : x = 0 := by
  obtain ⟨K,A,T,_,_,_,_,_,_,_,_,_,_,r,_,_,data⟩ := input
  have props := properties ρ U cp dense
  have := compact_kernel ρ U cp
  exact (data.restrictions cp hd norm).vanish h₁ h₂ hd norm props.1 props.2.1 props.2.2
    (rational_dense ρ (cosetAction ρ U)) U.toSubgroup cp (U.isOpen.mem_nhds U.one_mem) ℓ x

set_option maxHeartbeats 650000 in
theorem PlaneHypotheses.recognize (input : PlaneHypotheses ρ U)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    {x : X (GroupOf ρ U) (p ρ U).ker (Coeff ℓ)} (nx : x ≠ 0) :
    ℓ = 2 ∧ Hamilton F D := by
  have away : B.splitAway := by
    by_contra h
    exact nx ((input.odd h).zero cp dense h₁ h₂ hd norm x)
  have := compact_kernel ρ U cp
  obtain ⟨onto,op,_⟩ := properties ρ U cp dense
  obtain ⟨two,localData⟩ := ((input.split away).input cp dense h₁ h₂ hd norm onto).parity op nx
  exact ⟨two,input.localGlobal.identify hd away localData⟩

theorem PlaneHypotheses.vanish (input : PlaneHypotheses ρ U)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (hd : B.definite) (norm : B.NormTheorem)
    (nonHamilton : ¬ Hamilton F D) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      ∀ x : X (GroupOf ρ U) (p ρ U).ker k, x = 0 := by
  intro ℓ hl
  have : Fact ℓ.Prime := ⟨hl⟩
  refine ⟨Coeff ℓ,inferInstance,inferInstance,fun x => ?_⟩
  by_contra nx
  exact nonHamilton (input.recognize cp dense h₁ h₂ hd norm nx).2

end
end ACSP.Arithmetic
