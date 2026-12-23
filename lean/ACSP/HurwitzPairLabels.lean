import ACSP.HurwitzReadSite

/-!
# Evaluations on representatives of opposite pairs

The 63 coordinates of the quotient use the origin followed by
the nonzero sign orbits. The last coordinate of the extension
is a second copy of the mass at zero.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open LevelSpace Words Presentation Machine
local notation "K" => ZMod 5
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)

variable (a : k) (x : ℕ → Space K)

structure Labels (x : ℕ → Space K) : Prop where
  zero : x 0 = 0
  last : x 63 = 0
  distinct : ∀ i < 63, ∀ j < 63, x i = x j → i = j
  signs : ∀ i < 63, ∀ j < 63, j ≠ 0 → x i ≠ -x j

variable (h : Labels x)

omit [CharP k 2] in
include h in
theorem line_bits (i : ℕ) (hi : i < 256) :
    lineEntry (bitsFive a x i) = if i/4 = 63 then a^(i%4) else 0 := by
  by_cases last : i/4 = 63
  · rw [ite_eq_left last,bits_last a x h.last i hi (by omega),map_smul,entry_line,
      smul_eq_mul,mul_one]
  rw [ite_eq_right last,bitsFive,map_smul]
  by_cases z : i/4 = 0
  · rw [liftMass,ite_eq_left z,show lineEntry (F := K) (k := k) (0,1) = 0 from
      map_zero ((S K k).liftQ (LinearMap.proj (0 : Space K)) (fun _ hf =>
        LinearMap.mem_ker.mpr hf.1)),smul_zero]
  have nz : (0 : Space K) ≠ x (i/4) := fun e =>
    z (h.distinct _ (by omega) 0 (by decide) (e.symm.trans h.zero.symm))
  rw [liftMass,ite_eq_right z,entry_lower,Pi.single_eq_of_ne nz,smul_zero]

include h in
theorem projected_site (j : ℕ) (hj : j < 63) (i : ℕ) (hi : i < 252) :
    (projectEven (bitsFive a x i)).val (x j) =
      if i/4 = j then a^(i%4) else 0 := by
  rw [bitsFive,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  by_cases z : i/4 = 0
  · rw [liftMass,ite_eq_left z]
    have e : (projectEven (F := K) (k := k) (0,1)).val = delta K k := by
      change Lift.down ((S K k).mkQ 0,(1:k)) = _
      rw [Lift.down_apply,map_zero,one_smul,zero_add]
    have eq : x j = 0 ↔ 0 = j :=
      ⟨fun m => h.distinct _ (by decide) _ hj (h.zero.trans m.symm),
        fun m => by rw [← m,h.zero]⟩
    rw [e,z]
    simp [delta,eq,mul_ite]
  have lt : i/4 < 63 := by omega
  have neg : -x j ≠ x (i/4) := fun e => h.signs j hj _ lt z
    (by rw [← e,neg_neg])
  rw [liftMass,ite_eq_right z,project_lower]
  change a^(i%4) * ((Pi.single (x (i/4)) 1 : Functions K k) (x j) + (Pi.single (x (i/4)) 1 : Functions K k) (-x j)) = _
  rw [Pi.single_eq_of_ne neg,add_zero]
  split
  · rename_i e
    rw [e,Pi.single_eq_same,mul_one]
  rename_i ne
  rw [Pi.single_eq_of_ne (fun e => ne (h.distinct _ lt _ hj e.symm)),mul_zero]


end
end ACSP.Hurwitz.FiniteModel
