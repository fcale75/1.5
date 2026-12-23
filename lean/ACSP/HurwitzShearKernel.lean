import ACSP.HurwitzClassifiedCoordinates

/-! # Integral equivariance already forces the two support conditions -/
namespace ACSP.Hurwitz.LocalModel
open Sp Sp.Parameter Picard Picard.Sim Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ℚ_[p]
local notation "O" => PadicInt.subring p
variable {c : ℚ_[p]ˣ} (R : Scale c)
variable {k : Type} [Field k] [CharP k 2] (D : OddDivision.Parameters k p)
local notation "W" => Test k (Fin 3) ℚ_[p]
local notation "X" => Fin 3 → ℚ_[p]
local notation "Z" => Fin 3 → ℤ_[p]
local notation "Y" => Fin 3 → ZMod p
open FiniteModel
variable {G V : Type} [Group G] [AddCommGroup V] [Module k V]
    (C : CentralQuotient (ZMod p) G) (ρ : G →* V ≃ₗ[k] V)
local notation "M" => Matrix (Fin 3) (Fin 3) ℤ_[p]

def smallMatrix (i : Fin 3) (b : ℤ_[p]) : M := single i i (p*b)

theorem small_symm (i : Fin 3) (b : ℤ_[p]) : (smallMatrix i b).IsSymm :=
  transpose_single _ _ _

theorem small_reduction (i : Fin 3) (b : ℤ_[p]) :
    reducedShear (smallMatrix i b) (small_symm i b) = 1 := by
  have e : (smallMatrix i b).map PadicInt.toZMod = 0 := by
    ext r s
    simp [smallMatrix,Matrix.single_apply,apply_ite PadicInt.toZMod]
  apply Subtype.ext
  change fromBlocks 1 ((smallMatrix i b).map PadicInt.toZMod) 0 1 = _
  rw [e,fromBlocks_one]
  rfl

theorem small_local (i : Fin 3) (b : ℤ_[p]) :
    localShear (smallMatrix i b) (small_symm i b) =
      upper (single i i ((p:P) * b)) (transpose_single _ _ _) := by
  have e : (smallMatrix i b).map PadicInt.Coe.ringHom = single i i ((p:P)*b) := by
    ext r s
    simp [smallMatrix,Matrix.single_apply,apply_ite PadicInt.Coe.ringHom]
    rfl
  exact Subtype.ext (congrArg (fun m => fromBlocks 1 m 0 1) e)

variable (b : V →ₗ[k] Test k (Fin 3) ℚ_[p])
    (up : ∀ (B : Matrix (Fin 3) (Fin 3) ℤ_[p]) (h : B.IsSymm) v,
      b (ρ (C.π (reducedShear B h)) v) = D.base.Ω c (localShear B h) (b v))
    (sw : ∀ v, b (ρ (C.π (Sp.swap (Fin 3) 1)) v) = fourier D.base c (b v))

include up in
theorem shear_fixed (v : V) : FixedShears D.base c (b v) := by
  intro i t ht
  let r : ℤ_[p] := ⟨t,ht⟩
  have e := up _ (small_symm i r) v
  rw [small_reduction,map_one,map_one,small_local] at e
  exact e.symm

include up sw in
theorem local_map : LocalMap D C ρ c b := by
  have h := shear_fixed D C ρ b up
  refine ⟨fun v => ⟨h v,?_⟩,up,sw⟩
  rw [← sw]
  exact h _

end
end ACSP.Hurwitz.LocalModel
