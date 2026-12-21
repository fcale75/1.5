import ACSP.UpperUnits
import Mathlib.Topology.LocallyConstant.Basic

/-! # The two characters η and η times the cyclotomic character -/
namespace ACSP.Hecke
open Matrix Picard
noncomputable section
variable {G K : Type} [Group G] [Field K] (η κ : G →* Kˣ)

def characterPair : G →* GL (Fin 2) K :=
  diagGL.comp (MonoidHom.pi ![η,η * κ])

theorem pair_trace (g : G) :
    (characterPair η κ g).val.trace = ((κ g).val + 1) * (η g).val := by
  change (diagonal (fun i => (![η,η * κ] i g).val)).trace = _
  simp [trace,Fin.sum_univ_two]
  ring

theorem pair_kernel {H : Subgroup G} (a : H ≤ η.ker) (b : H ≤ κ.ker) :
    H ≤ (characterPair η κ).ker := by
  intro x hx
  have e : (MonoidHom.pi ![η,η * κ]) x = 1 := by
    ext i
    fin_cases i <;> simp [MonoidHom.mem_ker.mp (a hx),MonoidHom.mem_ker.mp (b hx)]
  rw [MonoidHom.mem_ker,characterPair,MonoidHom.comp_apply,e,map_one]

variable [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalRing K]

theorem pair_continuous (a : IsLocallyConstant η)
    (b : Continuous fun g => (κ g).val) (i j : Fin 2) :
    Continuous fun g => (characterPair η κ g).val i j := by
  have c : Continuous fun g => (η g).val := (a.comp Units.val).continuous
  change Continuous fun g => diagonal (fun t => (![η,η * κ] t g).val) i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact continuous_const | exact c | exact c.mul b

end
end ACSP.Hecke
