import ACSP.HurwitzLocalPeriod

/-! # Evaluation on the scaled integral lattice modulo p -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] {ψ : ℚ_[p] → kˣ}
    (A : Base (PadicInt.subring p) ψ)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]
local notation "Z" => Fin 3 → ℤ_[p]
local notation "Y" => Fin 3 → ZMod p

def point (x : Z) : X := fun i => R.s.val * x i

def residue (x : Z) : Y := fun i => PadicInt.toZMod (x i)

def represent (y : Y) : Z := fun i => (y i).val

theorem residue_represent (y : Y) : residue (represent y) = y := by
  funext i
  simp [residue,represent]

theorem point_diff (x y : Z) (h : residue x = residue y) :
    periodVector R (point R x - point R y) := by
  intro i
  have e : PadicInt.toZMod (x i - y i) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrFun h i
  have d : R.d ∣ x i - y i := by
    rcases R.depth with hd|hd
    · rw [hd]; exact one_dvd _
    rw [hd]; exact Picard.residue_divisible _ e
  obtain ⟨b,hb⟩ := d
  refine ⟨b,?_⟩
  rw [Pi.sub_apply,point,point,← mul_sub,← PadicInt.coe_sub,hb,PadicInt.coe_mul,mul_assoc]

def sample : W →ₗ[k] Functions (ZMod p) k where
  toFun f y := f.val (point R (represent y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sample_point {f : W} (h : Bound R (fourier A c f)) (x : Z) :
    sample R f (residue x) = f.val (point R x) := by
  have eq := period R A h _ (point_diff R (represent (residue x)) x
    (residue_represent _)) (point R x)
  rw [add_sub_cancel] at eq
  exact eq

end
end ACSP.Hurwitz.LocalModel
