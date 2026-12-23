import ACSP.KirillovMotion
import ACSP.LineDetection
import ACSP.LocalParameter
import ACSP.FrequencyExact

/-! # Whittaker functionals and their torus translates separate vectors -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NontriviallyNormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Weil Topology Filter
open Frequency Multiplicative
variable {ψ : P →+ Additive ℂˣ}

def unipotent (P : Type) [NontriviallyNormedField P] :
    Multiplicative P →* GL (Fin 2) P where
  toFun a := upper a.toAdd
  map_one' := upper_zero
  map_mul' a b := upper_add a.toAdd b.toAdd

def whittaker (τ : G →* Y ≃ₗ[ℂ] Y) (ψ : P →+ Additive ℂˣ) (L : Y →ₗ[ℂ] ℂ) : Prop :=
  ∀ a : P, ∀ x, L (τ (upper a) x) = (ψ a).toMul.val * L x

def multiplicityOne (τ : G →* Y ≃ₗ[ℂ] Y) (ψ : P →+ Additive ℂˣ) : Prop :=
  ∀ L : Y →ₗ[ℂ] ℂ, whittaker τ ψ L → L ≠ 0 →
    ∀ T : Y →ₗ[ℂ] ℂ, whittaker τ ψ T → ∃ c : ℂ, T = c • L

theorem torus_upper (u : Pˣ) (a : P) :
    torus u 1 * upper a = upper (u.val*a) * torus u 1 := by
  apply Units.ext
  simp only [Units.val_mul,torus_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two]

theorem torus_cancel (u : Pˣ) : torus u⁻¹ 1 * torus u 1 = 1 := by
  rw [torus_mul,inv_mul_cancel,one_mul]
  apply Units.ext
  rw [torus_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem char_lc (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) : IsLocallyConstant ψ := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with b hb
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact integral _ (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hb).le)

variable [IsUltrametricDist P] [ProperSpace P]
    [LocallyCompactSpace (GL (Fin 2) P)] [TotallyDisconnectedSpace (GL (Fin 2) P)]

theorem separate (sm : Smooth τ) (adm : Admissible τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (inf : ¬ FiniteDimensional ℂ Y)
    {t : ℕ} (nt : t ≠ 0) (small : ‖(t:P)‖ < 1)
    (lc : IsLocallyConstant ψ) (non : ∃ a, ψ a ≠ 0) {x : Y} (nx : x ≠ 0) :
    ∃ (L : Y →ₗ[ℂ] ℂ) (u : Pˣ), whittaker τ ψ L ∧ L (τ (torus u 1) x) ≠ 0 := by
  obtain ⟨a,move⟩ := upper_motion sm adm ir inf nx
  let ρ := τ.comp (unipotent P)
  have s : Smooth ρ := fun y => (sm y).comp_continuous (continuous_upper.comp continuous_toAdd)
  have per := periods_of_smooth ρ t (Nat.cast_ne_zero.mpr nt)
    (Balls.shrink_add (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small)) s
  obtain ⟨χ,occ,bad⟩ := detects_motion ρ (fun b c => (Commute.all b c).map ρ) per
    x (ofAdd a) move
  let φ : Multiplicative P →* ℂˣ :=
    { toFun := fun b => (ψ b.toAdd).toMul
      map_one' := by simp
      map_mul' := by intros; simp }
  have lφ : IsLocallyConstant (fun b => φ (ofAdd b)) := lc.comp Additive.toMul
  obtain ⟨z,hz⟩ := non
  have nφ : φ (ofAdd z) ≠ 1 := fun e => hz (Additive.toMul.injective e)
  obtain ⟨u,eq⟩ := Sp.Parameter.parameter lφ ⟨z,nφ⟩
    ((smooth_of_occurs ρ occ (s x)).comp_continuous continuous_ofAdd) ⟨a,bad⟩
  obtain ⟨f,nf,ev⟩ := (functional ρ χ x).mp occ
  refine ⟨f.comp (τ (torus u⁻¹ 1)).toLinearMap,u,?_,?_⟩
  · intro b y
    change f (τ (torus u⁻¹ 1) (τ (upper b) y)) = _ * f (τ (torus u⁻¹ 1) y)
    rw [← LinearEquiv.mul_apply,← map_mul,torus_upper,map_mul,LinearEquiv.mul_apply]
    have H := ev (ofAdd ((u⁻¹).val*b)) (τ (torus u⁻¹ 1) y)
    rw [eq,← mul_assoc,Units.mul_inv,one_mul] at H
    exact H
  change f (τ (torus u⁻¹ 1) (τ (torus u 1) x)) ≠ 0
  rw [← LinearEquiv.mul_apply,← map_mul,torus_cancel,map_one]
  exact nf

end
end ACSP.ClassSet.Kirillov
