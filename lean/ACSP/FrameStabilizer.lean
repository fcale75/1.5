import ACSP.FrameAction

/-! # Fixing one more axis identifies the fiber with a smaller frame space -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel LocalIsometry Module Topology Set Filter
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    {I : Type} [Fintype I] [DecidableEq I]
    (B : QuaternionModel ℝ D) (d : I → ℝˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "basis" => Pi.basisFun D I
variable (S : Finset I) (i : S)
local notation "X" => shell B (fun j : S => d j.val) i
local notation "E" => fixedOutside B d S
local notation "ax" => Pi.basisFun D I i.val
local notation "v₀" => vector B d S i
local notation "A₀" => equal_length B d S i
local notation "π₀" => orbit B d S i

theorem orbit_origin (g : E) : π₀ g = π₀ (origin B d S) ↔ act g.val ax = ax := by
  constructor
  · intro h
    rw [← orbit_eq B d S i g,h,orbit_eq]
    rfl
  intro h
  apply Subtype.ext
  apply pad_injective S
  change v₀ (π₀ g) = v₀ (π₀ (origin B d S))
  rw [orbit_eq,orbit_eq,h]
  rfl

def axisFiber : {g : E // π₀ g = π₀ (origin B d S)} ≃ₜ fixedOutside B d (S.erase i.val) where
  toFun g := ⟨g.val.val,by
    intro j hj
    by_cases eq : j = i.val
    · subst j
      exact (orbit_origin B d S i _).mp g.property
    exact g.val.property j (fun m => hj (Finset.mem_erase.mpr ⟨eq,m⟩))⟩
  invFun g := ⟨⟨g.val,fun j hj => g.property j
    (fun h => hj (Finset.mem_erase.mp h).2)⟩,
    (orbit_origin B d S i _).mpr (g.property i.val (Finset.notMem_erase _ _))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; exact continuous_subtype_val

theorem erase_axis [ContinuousStar D] [CompleteSpace D]
    (base : SimplyConnectedSpace X)
    (fiber : SimplyConnectedSpace (fixedOutside B d (S.erase i.val))) :
    SimplyConnectedSpace E := by
  apply (frameMotion B d S i).simply (orbit_ct B d S i) (origin B d S)
  exact (axisFiber B d S i).toHomotopyEquiv.simplyConnectedSpace

theorem empty_frame : SimplyConnectedSpace (fixedOutside B d ∅) := by
  have : Nonempty (fixedOutside B d ∅) := ⟨origin B d ∅⟩
  have : Subsingleton (fixedOutside B d ∅) := by
    constructor
    intro g h
    apply Subtype.ext
    apply rows_injective
    funext j
    exact (g.property j (Finset.notMem_empty _)).trans (h.property j (Finset.notMem_empty _)).symm
  infer_instance

def full_frame : G ≃ₜ fixedOutside B d Finset.univ where
  toFun g := ⟨g,by simp⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_id
  continuous_invFun := continuous_subtype_val

end
end ACSP.Arithmetic.RealIsometries
