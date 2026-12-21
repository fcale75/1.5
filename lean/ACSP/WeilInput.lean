import ACSP.GaussCharacteristic
import ACSP.CanonicalTwo
import ACSP.CanonicalThree
import ACSP.WeilAtSplit
import ACSP.WeilRestriction
import ACSP.PlaneInputs

/-!
# Local models at the auxiliary split prime

The auxiliary prime is odd. A nonzero representation
satisfying the rank bound and having no invariants forces
characteristic two by the Gauss sum identity. In that characteristic
the Weil representations are constructed directly from the conductor.
-/
namespace ACSP.OddDivision
open Sp Jacobi
noncomputable section
variable {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime] {p : Parameters (Coeff ℓ) t}

structure WeilInput (ℓ : ℕ) [Fact ℓ.Prime] (p : Parameters (Coeff ℓ) t) where
  odd : t ≠ 2

def Parameters.three (p : Parameters (Coeff ℓ) t) (h : ℓ = 2) (c : p.c) :
    ThreeVariables p.ψ c.val := by
  have : CharP (Coeff ℓ) 2 := by rw [← h]; infer_instance
  exact p.base.three (Units.mk0 _ (p.nz c.val c.property))

theorem WeilInput.canonical (p : Parameters (Coeff ℓ) t) (large : 3 < t) :
    WeilInput ℓ p := ⟨by omega⟩

def Parameters.two (p : Parameters (Coeff ℓ) t) (h : ℓ = 2) (c : p.c) :
    WeilCover p.D.lc c.val (GroupSp (Fin 2) ℚ_[t]) := by
  have : CharP (Coeff ℓ) 2 := by rw [← h]; infer_instance
  exact p.base.two p.D.lc (Units.mk0 _ (p.nz c.val c.property))

def WeilInput.models (W : WeilInput ℓ p) : LocalModels ℓ p where
  E := GroupSp (Fin 2) ℚ_[t]
  ie := Sp.Parameter.Base.topology _ _
  L := GroupSp (Fin 2) ℚ_[t]
  Q := Four ℚ_[t] × ℚ_[t]
  W := S (Coeff ℓ) ℚ_[t]
  Y := Three (Coeff ℓ) ℚ_[t]
  force _ R := R.odd_residue (p.base_of_odd W.odd) p.cond ℓ
  U h c := (p.two h c).model
  origin h c := (p.two h c).at_origin (by simpa only [h,Nat.cast_ofNat] using
    (CharP.cast_eq_zero (Coeff ℓ) ℓ))
  weil h _ ha := ThreeVariables.planeModels p.D (fun j => p.nz _ j.property) ha (p.three h)

end
end ACSP.OddDivision
