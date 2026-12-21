import ACSP.UnitaryPrime
import ACSP.AdelicPlane

/-! The unitary argument on the plane with the induced arithmetic completions. -/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {ρ : (B.hermitian d).group →* G}
    {U : OpenSubgroup G} {ℓ : ℕ} [Fact ℓ.Prime]

structure UnitarySetup (ρ : (B.hermitian d).group →* G) (U : OpenSubgroup G)
    (ℓ : ℕ) [Fact ℓ.Prime] where
  t : ℕ
  m : ℕ
  n : ℕ
  [pt : Fact t.Prime]
  [pm : Fact m.Prime]
  [pn : Fact n.Prime]
  large : 3 < t
  ne : ℓ ≠ t
  v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]
  w : Place B ℚ_[m]
  x : Place B ℚ_[n]
  S : SplitPlaces v G
  a : AuxiliaryFactor (p ρ U) (j ρ U) w
  b : AuxiliaryFactor (p ρ U) (j ρ U) x
  away : ∀ l g, (S.split l).proj (a.incl g) = 1
  central : ∀ l, Centrality (p ρ U).ker (p ρ U) (S.split l).incl.range
  params : Parameters (Coeff ℓ) t
  unitary : UnitaryData S b ℓ

attribute [instance] UnitarySetup.pt UnitarySetup.pm UnitarySetup.pn

namespace UnitarySetup

variable (u : UnitarySetup ρ U ℓ)

def first : Line.FirstPlace (p ρ U) ℓ :=
  u.S.firstPlace u.ne u.central (WeilInput.canonical u.params u.large)

set_option maxHeartbeats 1200000 in
theorem excludes [CharZero D] (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (onto : Function.Surjective (p ρ U)) :
    u.first.Excludes onto := by
  have props := properties ρ U cp dense
  have := compact_kernel ρ U cp
  exact u.S.excludes h₁ h₂ u.large u.ne onto props.2.1 props.2.2
    (rational_dense ρ (cosetAction ρ U)) U.toSubgroup cp (U.isOpen.mem_nhds U.one_mem)
    u.a u.b u.away u.central (WeilInput.canonical u.params u.large) (u.unitary.input cp u.ne)

end UnitarySetup
end
end ACSP.Arithmetic
