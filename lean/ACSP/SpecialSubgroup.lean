import ACSP.UnitaryColumns

/-!
# The special unitary subgroup in a quaternionic basis

Use left quaternionic modules. The inclusion of the quadratic field K
is a ring homomorphism, since its image need not be central. Among
ambient isometries require a matrix in SL₃(K) in the specified basis.
The subgroup construction works for any triple of vectors.
-/
namespace ACSP.Hermitian.Form
open Matrix
open scoped commutatorElement

section
variable {K D V : Type*} [CommRing K] [Ring D] [StarRing D] [AddCommGroup V] [Module D V]
    (ι : K →+* D) (v : Fin 3 → V) {H : Form D V}

def combine (M : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) : V := ∑ i, ι (M i j) • v i

omit [StarRing D] in
theorem combine_one (j : Fin 3) : combine ι v 1 j = v j := by
  simp [combine,Matrix.one_apply,ite_smul]

omit [StarRing D] in
theorem combine_mul (M N : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
    combine ι (combine ι v M) N j = combine ι v (M*N) j := by
  simp only [combine,Matrix.mul_apply,Finset.smul_sum,← mul_smul,
    map_sum,Finset.sum_smul,← map_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm (N l j)]

theorem combine_image (g : H.group) {M : Matrix (Fin 3) (Fin 3) K}
    (h : ∀ i, g.val (v i) = combine ι v M i) (N : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
    g.val (combine ι v N j) = combine ι v (M*N) j := by
  rw [← combine_mul]
  simp only [combine,map_sum,map_smul,h]

def special (H : Form D V) (ι : K →+* D) (v : Fin 3 → V) : Subgroup H.group where
  carrier := {g | ∃ M : SpecialLinearGroup (Fin 3) K, ∀ j, g.val (v j) = combine ι v M.val j}
  one_mem' := ⟨1,fun j => (combine_one ι v j).symm⟩
  mul_mem' := by
    rintro g h ⟨M,gm⟩ ⟨N,hn⟩
    refine ⟨M*N,fun j => ?_⟩
    change g.val (h.val (v j)) = _
    rw [hn,combine_image ι v g gm]
    rfl
  inv_mem' := by
    rintro g ⟨M,gm⟩
    refine ⟨M⁻¹,fun j => ?_⟩
    change g.val.symm (v j) = _
    apply g.val.injective
    rw [LinearEquiv.apply_symm_apply,combine_image ι v g gm,
      ← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,combine_one]

end

variable {K D V : Type*} [Field K] [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    (ι : K →+* D) (v : Fin 3 → V) {H : Form D V}

variable {F : Type*} [Field F] [Algebra F D] [Algebra F K]
    (base : ∀ a : F, ι (algebraMap F K a) = algebraMap F D a)

include base in
theorem special_of_ground (g : H.group) (M : SpecialLinearGroup (Fin 3) F)
    (act : Columns g v M.val) : g ∈ H.special ι v := by
  refine ⟨SpecialLinearGroup.map (algebraMap F K) M,fun j => ?_⟩
  rw [act]
  unfold combine
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun c : D => c • v i) (base (M.val i j)).symm

variable [CharZero D] [CharZero F] {e w z : V}

include base in
theorem commutator_special (B : QuaternionModel F D)
    (he : H.h e e ≠ 0) (ew : H.h e w = 0) (ze : H.h z e = 0) (zw : H.h z w = 0)
    (g : H.group) {r : D} (nr : r ≠ 0) (line : g.val e = r • (e+w)) :
    (⁅g,point he⁆ : H.group) ∈ H.special ι ![e,w,z] := by
  obtain ⟨M,act⟩ := ground_columns B he ew ze zw g nr line
  exact special_of_ground ι _ base _ M act

end ACSP.Hermitian.Form
