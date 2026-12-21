import ACSP.AlbertAxisSign
import ACSP.ColumnTopology
import ACSP.AlbertChartAction

/-! # Prescribing the last column of a quaternionic isometry -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))

open Hermitian Coordinates
open scoped Matrix
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] (B : QuaternionModel F D)
    (C : Coordinates F D O) (M : Composition F O)
local notation "H" => gram (D := D) (d:F)
local notation "W" => weights d

include B in
theorem last_column (z : Fin 3 → D)
    (length : ∑ i, (W i : F) • (star (z i) * z i) = algebraMap F D d.val) :
    ∃ u : isometries H, ∀ i, u.val.val i 2 = z i := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  let L := B.hermitian W
  let t : Col D := Pi.single 2 1
  have ht : L.h t t = algebraMap F D d.val := by
    simp [L,QuaternionModel.hermitian,t,Fin.sum_univ_three,weights]
  have hz : L.h (star z) (star z) = algebraMap F D d.val := by
    rw [← length]
    simp only [L,QuaternionModel.hermitian]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.star_apply,star_star,← Algebra.commutes, mul_assoc,Algebra.smul_def]
  obtain ⟨v,hv,_⟩ := Reversal.carry B d.ne_zero ht hz
  obtain ⟨u,rfl⟩ := (rowEquiv B d).surjective v
  change (Pi.single 2 1 : Col D) ᵥ* u.val.valᴴ = star z at hv
  rw [single_one_vecMul] at hv
  refine ⟨u,fun i => ?_⟩
  exact star_injective (congrFun hv i)

omit [CharZero F] in
theorem last_conjugate (u : isometries H) (j k : Fin 3) :
    conjugate u.val (lastAxis D) j k =
      ((W k : F) / d.val) • (u.val.val j 2 * star (u.val.val k 2)) := by
  unfold conjugate lastAxis
  rw [Matrix.mul_apply,Finset.sum_eq_single (2 : Fin 3),mul_single_apply_same,mul_one,
    ← inverse_formula d u,mul_gram,gram_mul,conjTranspose_apply]
  · fin_cases k <;> simp [weights,div_eq_mul_inv,smul_smul]
  · intro i _ hi
    rw [mul_single_apply_of_ne _ _ _ _ _ hi,zero_mul]
  simp

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem incl_injective : Function.Injective C.incl := fun x y h =>
  congrArg Prod.fst ((C.pair_incl x).symm.trans ((congrArg C.pair h).trans (C.pair_incl y)))

include M in
omit [CharZero F] in
theorem norm_preimage (x : D) : star x * x = M.norm (C.incl x) • (1:D) := by
  apply incl_injective C
  rw [← C.incl_mul,← C.incl_star,star_order M,M.norm_eq,map_smul,C.incl_one]

theorem axis_action (u : isometries H) (j k : Fin 3) :
    ((C.subgroup B d S u).val (e 2)).val j k =
      C.incl (conjugate u.val (lastAxis D) j k) := by
  have eq : (e 2).val = C.encode d (lastAxis D,0) := by
    rw [e_val,C.encode_zero]
    ext i l
    change single 2 2 (1:O) i l = C.incl (lastAxis D i l)
    fin_cases i <;> fin_cases l <;> simp [lastAxis,C.incl_one]
  change C.encode d (act u.val (C.decode d (e 2).val)) j k = _
  rw [eq,C.decode_encode,act,mulVec_zero,C.encode_zero]
  rfl

end
end ACSP.Cayley.Double.Corner
