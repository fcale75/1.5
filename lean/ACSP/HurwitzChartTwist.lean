import ACSP.HurwitzIntegralMultiplier
import ACSP.HurwitzCompactChart
import ACSP.StandardSlice

/-! # Twisting the local coordinates by an integral similitude -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "J₆" => Fin 3 ⊕ Fin 3
open Sp Sp.Parameter
local notation "Sₚ" => GroupSp (Fin 3) ℚ_[p]
local notation "S₀" => GroupSp (Fin 3) (ZMod p)

def innerSp (a : Sₚ) : Sₚ ≃ₜ* Sₚ :=
  { MulAut.conj a with
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }

variable (u : ℤ_[p]ˣ) (b : CompactSp p)

def twist : Sₚ ≃ₜ* Sₚ :=
  (similitude (pUnit u)).trans (innerSp (embed p b))

theorem twist_value (x : Sₚ) :
    twist u b x = embed p b * change (pUnit u) x * (embed p b)⁻¹ := rfl

theorem twist_integral (x : Sₚ) :
    (∀ i j, ‖(twist u b x).val i j‖ ≤ 1) ↔ ∀ i j, ‖x.val i j‖ ≤ 1 := by
  let K := matrices (PadicInt.subring p) (Fin 3)
  have hb : embed p b ∈ K := (range_embed _).mp ⟨b,rfl⟩
  change twist u b x ∈ K ↔ x ∈ K
  rw [twist_value,K.mul_mem_cancel_right (K.inv_mem hb),K.mul_mem_cancel_left hb]
  exact change_integral (PadicInt.subring p) (pUnit u) u.val.property u.inv.property x

theorem twist_reduction (A B : CompactSp p) (h : embed p A = twist u b (embed p B)) :
    reduce p A = reduce p b * change (fUnit u) (reduce p B) * (reduce p b)⁻¹ := by
  have t : embed p (b⁻¹ * A * b) = change (pUnit u) (embed p B) := by
    rw [map_mul,map_mul,map_inv,h,twist_value,← mul_assoc _ _ (embed p b)⁻¹,inv_mul_cancel_left,inv_mul_cancel_right]
  have r := change_reduce u _ _ t
  rw [← r,← map_mul,← map_inv,← map_mul,← mul_assoc b _ b,mul_inv_cancel_left,mul_inv_cancel_right]

theorem twist_shear (B : Shear.Mat ℚ_[p]) (s : B.IsSymm) :
    twist u b (upper ((pUnit u).inv • B) (s.smul _)) =
      embed p b * upper B s * (embed p b)⁻¹ := by
  rw [twist_value,change_upper]
  have t : (pUnit u).val • ((pUnit u).inv • B) = B := by
    rw [smul_smul,Units.val_inv,one_smul]
  have a : upper ((pUnit u).val • ((pUnit u).inv • B)) ((s.smul _).smul _) = upper B s :=
    Subtype.ext (congrArg (fun D => fromBlocks 1 D 0 1) t)
  rw [a]

end
end ACSP.Hurwitz.Integral
