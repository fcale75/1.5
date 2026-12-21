import ACSP.KubotaIdentity
import ACSP.LocalTorusTest
import ACSP.MeasurableTorus

/-! # The measurable circle cocycle on one plane -/
namespace ACSP.Kubota
noncomputable section
open Hecke QuadraticForms
open Kernel Filter Topology TopologicalSpace
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

open Matrix Sp
local notation "G" => GroupSp (Fin 1) K
local notation "i₀" => (Sum.inl 0 : Fin 1 ⊕ Fin 1)
local notation "i₁" => (Sum.inr 0 : Fin 1 ⊕ Fin 1)

attribute [local instance] symplectic_second symplectic_topology

def angle (x : C2) : Kernel.Circle := if x = 1 then 0 else half

theorem angle_one : angle 1 = 0 := by simp [angle]

theorem angle_mul (x y : C2) : angle (x*y) = angle x + angle y := by
  by_cases hx : x = 1
  · rw [hx,one_mul,angle_one,zero_add]
  by_cases hy : y = 1
  · rw [hy,mul_one,angle_one,add_zero]
  have e := (show ∀ u v : C2, u ≠ 1 → v ≠ 1 → u*v = 1 by decide) x y hx hy
  rw [e,angle_one]
  have h : half + half = 0 := by
    unfold half
    rw [← AddCircle.coe_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num,AddCircle.coe_period]
  simp [angle,hx,hy,h]

theorem angle_parity (x : C2) : parity (angle x) = x := by
  have h : half ≠ 0 := by
    intro eq
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff _).mp eq
    rw [zsmul_eq_mul,mul_one] at hn
    have lo : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; norm_num)
    have hi : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by rw [hn]; norm_num)
    omega
  apply (show ∀ u v : C2, (u = 1 ↔ v = 1) → u = v by decide)
  rw [parity_one,angle]
  split <;> simp [*]

theorem angle_continuous [CompleteSpace K] :
    Continuous (fun p : Kˣ × Kˣ => angle (pair p.1 p.2)) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  filter_upwards [((Units.continuous_val.comp continuous_fst).tendsto p).eventually
    (LocalPower.square_near p.1.ne_zero),
    ((Units.continuous_val.comp continuous_snd).tendsto p).eventually
    (LocalPower.square_near p.2.ne_zero)] with q h k
  obtain ⟨u,hu,eq⟩ := h
  obtain ⟨v,hv,e⟩ := k
  have a : q.1 = p.1 * Units.mk0 u hu ^ 2 := Units.ext eq
  have b : q.2 = p.2 * Units.mk0 v hv ^ 2 := Units.ext e
  rw [a,b,pair_change,pair_symm,pair_change,pair_symm]

omit [CharZero K] in
theorem X_measurable [MeasurableSpace (GroupSp (Fin 1) K)] [BorelSpace (GroupSp (Fin 1) K)]
    [MeasurableSpace Kˣ] [BorelSpace Kˣ] : Measurable (X (K := K)) := by
  classical
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have r : Set.range (Units.val : Kˣ → K) = {x | x ≠ 0} :=
    Set.ext fun x => ⟨by rintro ⟨u,rfl⟩; exact u.ne_zero,fun h => ⟨Units.mk0 x h,rfl⟩⟩
  have m := Units.isEmbedding_val₀.measurableEmbedding (f := (Units.val : Kˣ → K))
    (by rw [r]; exact isOpen_ne_fun continuous_id continuous_const |>.measurableSet)
  apply m.measurable_comp_iff.mp
  have c : Continuous (C (K := K)) := ((continuous_subtype_val.matrix_elem _ _))
  have d : Continuous (D (K := K)) := ((continuous_subtype_val.matrix_elem _ _))
  have eq : Units.val ∘ X (K := K) = fun g => if C g = 0 then D g else C g := by
    funext g
    split
    · exact X_upper ‹_›
    exact X_lower ‹_›
  rw [eq]
  exact Measurable.ite (isClosed_eq c continuous_const).measurableSet d.measurable c.measurable

variable [PolishSpace K] [Bilinear K]

set_option maxHeartbeats 1000000 in
def plane [CompleteSpace K] : measurableCocycles (GroupSp (Fin 1) K) := by
  let _ : MeasurableSpace (GroupSp (Fin 1) K) := borel _
  have : BorelSpace (GroupSp (Fin 1) K) := ⟨rfl⟩
  let _ : MeasurableSpace Kˣ := borel _
  have : BorelSpace Kˣ := ⟨rfl⟩
  have : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.isInducing.secondCountableTopology
  refine ⟨fun p => angle (cocycle p.1 p.2),?_,fun x => ?_,fun x => ?_,fun x y z => ?_,0,?_⟩
  · have m := X_measurable (K := K)
    have l : Measurable (fun p : G × G => X p.1) := m.comp measurable_fst
    have r : Measurable (fun p : G × G => X p.2) := m.comp measurable_snd
    have t : Measurable (fun p : G × G => X (p.1*p.2)) := m.comp measurable_mul
    have mc : Measurable (fun p : Kˣ × Kˣ => angle (pair p.1 p.2)) :=
      (angle_continuous (K := K)).measurable
    have mp : Measurable (fun p : G × G => (X p.1 / X (p.1*p.2),X p.2 / X (p.1*p.2))) :=
      (l.div t).prodMk (r.div t)
    exact mc.comp mp
  · exact (congrArg angle (cocycle_one x)).trans angle_one
  · exact (congrArg angle (cocycle_one_right x)).trans angle_one
  · dsimp only
    rw [← angle_mul,← angle_mul,cocycle_law]
  simp [cocycle_one,angle_one]

theorem plane_two [CompleteSpace K] (x y : G) :
    (plane (K := K)).val (x,y) + (plane (K := K)).val (x,y) = 0 := by
  change angle (cocycle x y) + angle (cocycle x y) = 0
  rw [← angle_mul,cancel_sign,angle_one]

end
end ACSP.Kubota
