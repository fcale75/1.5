import ACSP.AlbertLocalStabilizer
import ACSP.LocalSteps

/-! # Reaching a projector through its quaternionic plane at a finite place -/
namespace ACSP.Cayley.Double.Corner.Local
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
variable {D : Type} [Ring D] [StarRing D] [Algebra F D] (B : QuaternionModel F D)
    (C : Coordinates F D O) (M : Composition F O)
local notation "H" => gram (D := D) (d:F)
local notation "W" => weights d

include B in
theorem last_column (z : Fin 3 → D)
    (length : ∑ i, (W i : F) • (star (z i) * z i) = algebraMap F D d.val) :
    ∃ u : isometries H, ∀ i, u.val.val i 2 = z i := by
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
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
  have all : HasSteps (⊤ : Subgroup L.group) := fun _ _ _ _ => Subgroup.mem_top _
  obtain ⟨v,_,hv,_⟩ := HasSteps.carry B all (d := d) ht hz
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

theorem axis_to_projector (x : Fin 3 → O) (z : Fin 3 → D) (hz : ∀ i, C.incl (z i) = x i)
    (nl : columnLength M W x ≠ 0) (y : D) (ny : M.norm (C.incl y) = d.val / columnLength M W x) :
    ∃ u : isometries H, ((C.subgroup B d S u).val (e 2)).val = projector M W x := by
  let l := columnLength M W x
  have length : ∑ i, (W i : F) • (star (z i * y) * (z i * y)) = algebraMap F D d.val := by
    have r (i) : star (z i * y) * (z i * y) = (M.norm (x i) * (d.val / l)) • (1:D) := by
      rw [norm_preimage C M,← C.incl_mul,hz,M.norm_mul,ny]
    simp only [r,smul_smul,← Finset.sum_smul,← mul_assoc,← Finset.sum_mul]
    change (l * (d.val / l)) • (1:D) = _
    rw [mul_div_cancel₀ _ nl,Algebra.algebraMap_eq_smul_one]
  obtain ⟨u,hu⟩ := last_column (d := d) B (fun i => z i * y) length
  have n : y * star y = (d.val / l) • (1:D) := by
    rw [(B.comm y).eq,norm_preimage C M y,ny]
  refine ⟨u,Matrix.ext fun i j => ?_⟩
  rw [axis_action,last_conjugate,hu,hu,star_mul,← mul_assoc,mul_assoc (z i) y,
    n,mul_smul_comm,mul_one,
    smul_mul_assoc,smul_smul,map_smul,← C.incl_mul,← C.incl_star,hz,hz]
  have c : (W j : F) / d.val * (d.val / l) = (W j : F) / l := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ d.ne_zero]
  rw [c]
  rfl

end
end ACSP.Cayley.Double.Corner.Local
