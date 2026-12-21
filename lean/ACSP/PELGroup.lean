import ACSP.PELTrace

/-! # Recovering the Hermitian similitude equation from the rational pairing -/
namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [StarRing K] [NumberField K]
local notation "V" => Fin 3 → K
variable (w : K) (H : Mat K)

theorem recover (nz : w ≠ 0) {A B : Mat K}
    (eq : ∀ x y, pairing w A x y = pairing w B x y) : A = B := by
  have r (x : V) : x ᵥ* (A - B) = 0 := by
    apply separate w _ nz
    intro y
    rw [pairing_apply,sub_mulVec,dotProduct_sub,mul_sub,map_sub]
    exact sub_eq_zero.mpr (eq x y)
  apply sub_eq_zero.mp
  ext i j
  have h := congrFun (r (Pi.single i 1)) j
  rw [vecMul,single_dotProduct,one_mul] at h
  exact h

theorem pullback (A : Mat K) (x y : V) :
    pairing w (Aᵀ * H * (starRingEnd K).mapMatrix A) x y =
    pairing w H (A *ᵥ x) (A *ᵥ y) := by
  have eq : star (A *ᵥ y) = (starRingEnd K).mapMatrix A *ᵥ star y :=
    funext fun i => (starRingEnd K).map_mulVec A y i
  rw [pairing_apply,pairing_apply,eq,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]

theorem scale (c : ℚ) (x y : V) :
    pairing w (algebraMap ℚ K c • H) x y = c * pairing w H x y := by
  rw [pairing_apply,pairing_apply,smul_mulVec,dotProduct_smul,smul_eq_mul,
    mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem mem_iff (nz : w ≠ 0) (g : Pairs K) :
    g ∈ GU H ↔ ∀ x y : V, pairing w H (g.2.val *ᵥ x) (g.2.val *ᵥ y) =
      g.1.val * pairing w H x y := by
  change preservesUpTo H g ↔ _
  unfold preservesUpTo
  constructor
  · intro e x y
    rw [← pullback,e,scale]
  intro h
  apply recover w nz
  intro x y
  rw [pullback,scale,h]

end
end ACSP.Picard.Sim.PEL
