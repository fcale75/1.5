import ACSP.TorusCocycle

/-! # Borel measurability of the torus symbol -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

open TopologicalSpace
variable [TopologicalSpace K] [IsTopologicalRing K] [PolishSpace K]
    [BorelSpace (GroupSp I K)]
attribute [local instance] symplectic_second symplectic_topology

theorem measurable_x [MeasurableSpace K] [BorelSpace K] : Measurable (X i c) := by
  have v : Continuous (param (K := K) i) :=
    (continuous_id.smul (continuous_const (y := ReflectionRoot.first (P := K) i))).subtype_mk _
  have u : Continuous (fun t : K => upperShear ((3:K)⁻¹ • param i t)) :=
    upperShear_continuous.comp ((continuous_const (y := (3:K)⁻¹)).smul v)
  rw [show X i c = fun t => _ from funext (x_eq i c)]
  unfold Dilation.lift
  simp only [commutatorElement_def]
  have m := (measurable_section c).comp u.measurable
  exact ((measurable_const.mul m).mul measurable_const).mul m.inv

theorem measurable_y [MeasurableSpace K] [BorelSpace K] : Measurable (Y i c) := by
  rw [show Y i c = fun t => _ from funext (y_eq i c)]
  exact (measurable_const.mul ((measurable_x i c).comp measurable_neg)).mul measurable_const

theorem measurable_w [MeasurableSpace Kˣ] [BorelSpace Kˣ] : Measurable (W i c) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have n : Continuous (fun a : Kˣ => -a.inv) := (Units.continuous_val.comp continuous_inv).neg
  have m := (measurable_x i c).comp Units.continuous_val.measurable
  rw [show W i c = fun a => _ from funext (w_eq i c)]
  exact (m.mul ((measurable_y i c).comp n.measurable)).mul m

theorem measurable_t [MeasurableSpace Kˣ] [BorelSpace Kˣ] : Measurable (T i c) := by
  rw [show T i c = fun a => _ from funext (t_eq i c)]
  exact (measurable_w i c).mul measurable_const

theorem measurable_symbol (z : BorelKernel (1 : Unit →* H)) :
    @Measurable (Kˣ × Kˣ) Kernel.Circle (borel _) _ (fun p => symbol i z p.1 p.2) := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* H)) z
  let : MeasurableSpace Kˣ := borel Kˣ
  have : BorelSpace Kˣ := ⟨rfl⟩
  let : MeasurableSpace (Kˣ × Kˣ) := borel _
  have : BorelSpace (Kˣ × Kˣ) := ⟨rfl⟩
  simp_rw [symbol_word]
  have m := measurable_t i u
  exact measurable_coord.comp (((m.comp continuous_fst.measurable).mul
    (m.comp continuous_snd.measurable)).mul (m.comp continuous_mul.measurable).inv)

end RankOne

end
end ACSP.Sp

