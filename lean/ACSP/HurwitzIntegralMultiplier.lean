import ACSP.HurwitzSymplecticLift
import ACSP.HurwitzIntegralEmbedding
import ACSP.SymplecticLevel

/-! # A unit similitude commutes with passage to the residue field -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "J₆" => Fin 3 ⊕ Fin 3
open Sp Sp.Parameter
local notation "Sₚ" => GroupSp (Fin 3) ℚ_[p]
local notation "S₀" => GroupSp (Fin 3) (ZMod p)

def weight {R : Type} [CommRing R] (a : R) : Matrix J₆ J₆ R :=
  diagonal (Sum.elim (fun _ => a) (fun _ => 1))

theorem map_weight {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    (weight a).map f = weight (f a) := by
  ext i j
  by_cases h : i = j
  · subst j
    cases i <;> simp [weight]
  simp [weight,h]

variable {F : Type} [Field F]

theorem weight_act (c : Fˣ) (x : Vec (Fin 3) F) : weight c.val *ᵥ x = scale c x := by
  funext i
  rw [weight,mulVec_diagonal]
  cases i <;> simp [scale]

theorem change_iff (c : Fˣ) (A B : GroupSp (Fin 3) F) :
    A = change c B ↔ A.val * weight c.val = weight c.val * B.val := by
  constructor
  · intro h
    subst A
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,← mulVec_mulVec,weight_act,weight_act]
    exact change_act _ _ _
  intro h
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  have t := congrArg (fun m : Matrix J₆ J₆ F => m *ᵥ scale c⁻¹ (basis F i)) h
  rw [← mulVec_mulVec,← mulVec_mulVec,weight_act,weight_act,back] at t
  exact t.trans (transfer_act c B (basis F i)).symm

def pUnit (u : ℤ_[p]ˣ) : ℚ_[p]ˣ :=
  Units.map PadicInt.Coe.ringHom.toMonoidHom u

def fUnit (u : ℤ_[p]ˣ) : (ZMod p)ˣ :=
  Units.map PadicInt.toZMod.toMonoidHom u

theorem change_reduce (u : ℤ_[p]ˣ) (A B : CompactSp p)
    (h : embed p A = change (pUnit u) (embed p B)) :
    reduce p A = change (fUnit u) (reduce p B) := by
  have t := (change_iff _ _ _).mp h
  have law {R : Type} [Field R] (f : ℤ_[p] →+* R) (X : CompactSp p) :
      (X.val * weight u.val).map f = X.val.map f * weight (f u.val) := by
    rw [Matrix.map_mul,map_weight]
  have eq : A.val * weight u.val = weight u.val * B.val := by
    let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
    have r : (A.val * weight u.val).map f = (weight u.val * B.val).map f := by
      rw [law f,Matrix.map_mul,map_weight]
      exact t
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun m => m i j) r)
  apply (change_iff _ _ _).mpr
  have r := congrArg (fun m => m.map PadicInt.toZMod) eq
  rw [law,Matrix.map_mul,map_weight] at r
  exact r

end
end ACSP.Hurwitz.Integral
