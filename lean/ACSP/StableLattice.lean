import ACSP.MaximalFrame

/-!
# Integral models of continuous representations

No completeness or local compactness is needed for the coefficient
field. The integral model has the same traces and kernel.
-/
namespace ACSP.Hecke
open Topology Matrix OddDivision
noncomputable section
variable {G K I : Type} [Group G] [TopologicalSpace G] [NormedField K]
    [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I K

variable [IsUltrametricDist K] (ρ : G →* GL I K)
    (bound : ∀ g i j, ‖(ρ g).val i j‖ ≤ 1)

def entries (bound : ∀ g i j, ‖(ρ g).val i j‖ ≤ 1) :
    G →* Matrix I I (order K) where
  toFun g := Matrix.of fun i j => ⟨(ρ g).val i j,bound g i j⟩
  map_one' := by
    ext i j
    change (ρ 1).val i j = (order K).subtype.mapMatrix (1 : Matrix I I (order K)) i j
    rw [map_one,Units.val_one,map_one]
  map_mul' g h := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    change (ρ (g*h)).val i j = (order K).subtype.mapMatrix (_ * _) i j
    rw [map_mul,Units.val_mul,map_mul]
    rfl

structure IntegralModel (ρ : G →* GL I K) where
  τ : G →* GL I (order K)
  cont : ∀ i j, Continuous (fun g => (τ g).val i j)
  b : GL I K
  conj : ∀ g, (order K).subtype.mapMatrix (τ g).val = (b⁻¹ * ρ g * b).val

def integralModel [CompactSpace G] (cont : ∀ i j, Continuous (fun g => (ρ g).val i j)) :
    IntegralModel ρ := by
  let b := (bounded_conjugate ρ cont).choose
  let π := (MulAut.conj b⁻¹).toMonoidHom.comp ρ
  have eq (g : G) : π g = b⁻¹ * ρ g * b := by
    change b⁻¹ * ρ g * (b⁻¹)⁻¹ = _
    rw [inv_inv]
  have int (g : G) (i j : I) : ‖(π g).val i j‖ ≤ 1 := by
    rw [eq]
    exact (bounded_conjugate ρ cont).choose_spec g i j
  let τ := (entries π int).toHomUnits
  have coe (g : G) : (order K).subtype.mapMatrix (τ g).val = (b⁻¹ * ρ g * b).val := by
    rw [← eq]
    rfl
  refine ⟨τ,?_,b,coe⟩
  intro i j
  apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  change Continuous (fun g => (order K).subtype.mapMatrix (τ g).val i j)
  simp only [coe,Units.val_mul]
  have ct : Continuous (fun g => (ρ g).val) := continuous_matrix cont
  exact ((continuous_const.matrix_mul ct).matrix_mul continuous_const).matrix_elem i j

namespace IntegralModel
variable {ρ} (M : IntegralModel ρ)

theorem trace (g : G) : ((M.τ g).val.trace).val = (ρ g).val.trace := by
  change (order K).subtype _ = _
  rw [AddMonoidHom.map_trace,← RingHom.mapMatrix_apply,M.conj,Units.val_mul,
    Units.val_mul,Matrix.trace_mul_cycle,Units.mul_inv,one_mul]

theorem kernel : M.τ.ker = ρ.ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  have inj : Function.Injective ((order K).subtype.mapMatrix : Matrix I I (order K) → Mat) := by
    intro x y e
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun a => a i j) e)
  rw [← Units.val_inj,← inj.eq_iff,M.conj,Units.val_one,map_one,← Units.val_one,Units.val_inj]
  constructor
  · intro e
    have h := congrArg (fun a => M.b * a * M.b⁻¹) e
    simpa only [mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using h
  intro e
  rw [e,mul_one,inv_mul_cancel]

end IntegralModel

end
end ACSP.Hecke
