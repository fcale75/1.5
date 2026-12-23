import ACSP.DihedralIntegralGroup

/-! # Integral coordinate representation of the level subgroup -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable {O : Type} [Ring O] [StarRing O] (ι : OrderEmbedding O D)
local notation "mapO" => (ι.inc.mapMatrix (m := Fin 3 ⊕ Fin m))

theorem map_injective : Function.Injective (mapO) := Matrix.map_injective ι.inj

def integralRep : A.levelTwo ι →* Matrix (J) (J) O where
  toFun := A.integralMatrix ι
  map_one' := by
    apply map_injective ι
    rw [integral_map,Subgroup.coe_one,map_one,map_one]
  map_mul' g h := by
    apply map_injective ι
    rw [map_mul,integral_map,integral_map,integral_map,Subgroup.coe_mul,map_mul]

theorem rep_map (g : A.levelTwo ι) : mapO (A.integralRep ι g) = A.matrixRep g.val :=
  A.integral_map ι g

theorem integral_injective : Function.Injective (A.integralRep ι) := by
  intro g h e
  apply Subtype.ext
  apply A.matrixRep_injective
  rw [← A.rep_map ι g,← A.rep_map ι h,e]

theorem integral_rosati (g : A.levelTwo ι) :
    (A.integralRep ι g)ᴴ * theta O m * A.integralRep ι g = theta O m := by
  apply map_injective ι
  rw [map_mul,map_mul,star_map,theta_map,rep_map,A.rosati]

theorem level_iff (g : H.group) :
    g ∈ A.levelTwo ι ↔ ∃ M : (Matrix (J) (J) O)ˣ,
      mapO M.val = A.matrixRep g ∧ ∃ X, M.val = 1 + X + X := by
  constructor
  · intro h
    let u : A.levelTwo ι := ⟨g,h⟩
    let f := A.integralRep ι
    exact ⟨⟨f u,f u⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
      by rw [← map_mul,inv_mul_cancel,map_one]⟩,A.rep_map ι u,A.integral_level ι u⟩
  rintro ⟨M,h,X,hx⟩
  exact ⟨X,by rw [← h,hx,map_add,map_add,map_one]⟩

end
end ACSP.Hermitian.Form.UnitPair.Frame
