import ACSP.TernaryDescent
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Reducing a p-adic isotropic vector modulo the square of the prime -/
namespace ACSP.Ternary
open Matrix
noncomputable section

def Isotropic {K : Type} [Field K] (A : Mat K) : Prop :=
  ∃ x, x ≠ 0 ∧ q A x = 0

variable {A : Mat ℚ} {B : Mat ℤ}

theorem map_cast {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (B : Mat ℤ) :
    f.mapMatrix (castMat R B) = castMat S B := by
  ext i j
  exact map_intCast f (B i j)

theorem Realizes.isotropic {K : Type} [Field K] (f : ℚ →+* K)
    (h : Realizes A B) (iso : Isotropic (f.mapMatrix A)) : Isotropic (castMat K B) := by
  obtain ⟨P,nz,e⟩ := h
  let U := f.mapMatrix P
  have unit : IsUnit U.det := by
    unfold U
    rw [← f.map_det]
    exact (isUnit_iff_ne_zero.mpr nz).map f
  have eq : Uᵀ * f.mapMatrix A * U = castMat K B := by
    change f.mapMatrix Pᵀ * _ * f.mapMatrix P = _
    rw [← map_mul,← map_mul,e,map_cast]
  obtain ⟨x,nx,z⟩ := iso
  have back : U *ᵥ (U⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec,mul_nonsing_inv _ unit,one_mulVec]
  refine ⟨U⁻¹ *ᵥ x, ?_,by rw [← eq,q_change,back,z]⟩
  intro bad
  rw [bad,mulVec_zero] at back
  exact nx back.symm

variable {p : ℕ} [hp : Fact p.Prime]

theorem integral_zero (h : Isotropic (castMat ℚ_[p] B)) :
    ∃ (y : Vec ℤ_[p]) (j : Fin 3), y j = 1 ∧ q (castMat ℤ_[p] B) y = 0 := by
  obtain ⟨x,nx,z⟩ := h
  obtain ⟨j,_,max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  have nz : x j ≠ 0 := by
    intro bad
    apply nx
    ext i
    exact norm_le_zero_iff.mp ((max i (Finset.mem_univ _)).trans (by simp [bad]))
  let y : Vec ℤ_[p] := fun i => ⟨x i / x j,by
    rw [norm_div,div_le_one (norm_pos_iff.mpr nz)]
    exact max i (Finset.mem_univ _)⟩
  have eq : PadicInt.Coe.ringHom ∘ y = (x j)⁻¹ • x := by
    funext i
    exact div_eq_inv_mul _ _
  refine ⟨y,j,PadicInt.ext (by change x j / x j = _; rw [div_self nz,PadicInt.coe_one]),?_⟩
  apply PadicInt.ext
  change PadicInt.Coe.ringHom (q _ y) = _
  rw [q_map,map_cast,eq,q_smul,z,mul_zero,PadicInt.coe_zero]

theorem primitive_zero (h : Isotropic (castMat ℚ_[p] B)) :
    ∃ x, Primitive p x ∧ (p:ℤ)^2 ∣ q B x := by
  have : Fact (1 < p^2) := ⟨Nat.one_lt_pow (by decide) hp.out.one_lt⟩
  obtain ⟨y,j,unit,z⟩ := integral_zero h
  let f : ℤ_[p] →+* ZMod (p^2) := PadicInt.toZModPow 2
  let x : Vec ℤ := fun i => (f (y i)).val
  have eq : Int.castRingHom (ZMod (p^2)) ∘ x = f ∘ y := by
    ext i
    simp [x]
  refine ⟨x,⟨j,?_⟩,?_⟩
  · have a : x j = 1 := by unfold x; rw [unit,map_one,ZMod.val_one,Int.natCast_one]
    rw [a]
    exact fun d => hp.out.not_dvd_one (by exact_mod_cast d)
  · rw [← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod (p^2))) (q B x) = 0
    rw [q_map,eq]
    have e := congrArg f z
    rw [q_map,map_cast,map_zero] at e
    exact e

end
end ACSP.Ternary
