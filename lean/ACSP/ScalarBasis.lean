import ACSP.SpecialSubgroup

/-!
# Changing the scalar on one axis

A change of basis over the quadratic field preserves the special
unitary subgroup. We use the case of a ground field scalar on the
second axis so the basis vectors can be kept near unit length.
-/
namespace ACSP.Hermitian.Form
open Matrix
open scoped Matrix commutatorElement

section
variable {K D V : Type*} [CommRing K] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] (ι : K →+* D) (v : Fin 3 → V) {H : Form D V}

theorem return_basis {L N : Matrix (Fin 3) (Fin 3) K} (inv : L*N = 1)
    {g : H.group} (h : g ∈ H.special ι (combine ι v L)) : g ∈ H.special ι v := by
  obtain ⟨M,act⟩ := h
  have det : (L * (M.val * N)).det = 1 := by
    rw [det_mul,det_mul,M.property,one_mul,← det_mul,inv,det_one]
  refine ⟨⟨_,det⟩,?_⟩
  intro j
  have a := combine_image ι (combine ι v L) g act N j
  rw [combine_mul,inv,combine_one,combine_mul] at a
  exact a

end

variable {K D V : Type*} [Field K] [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module D V] (ι : K →+* D) (v : Fin 3 → V) {H : Form D V}

theorem rescale {e w z : V} {b : K} (nb : b ≠ 0) {g : H.group}
    (h : g ∈ H.special ι ![e,ι b • w,z]) : g ∈ H.special ι ![e,w,z] := by
  let L := diagonal ![(1:K),b,1]
  let N := diagonal ![(1:K),b⁻¹,1]
  have inv : L*N = 1 := by
    unfold L N
    rw [diagonal_mul_diagonal]
    have eq : (fun i : Fin 3 => ![(1:K),b,1] i * ![(1:K),b⁻¹,1] i) = fun _ => 1 := by
      funext i
      fin_cases i <;> simp [nb]
    rw [eq,diagonal_one]
  apply return_basis ι _ inv
  have eq : combine ι ![e,w,z] L = ![e,ι b • w,z] := by
    funext i
    fin_cases i <;> simp [combine,Fin.sum_univ_three,L,diagonal_apply]
  rwa [eq]

variable {F : Type*} [Field F] [Algebra F D] [Algebra F K] [CharZero F] [CharZero D]
    {e w z : V}

theorem scaled_commutator (base : ∀ a : F, ι (algebraMap F K a) = algebraMap F D a)
    (B : QuaternionModel F D) (he : H.h e e ≠ 0) (ew : H.h e w = 0)
    (ze : H.h z e = 0) (zw : H.h z w = 0) (g : H.group) {r : D} {b : F}
    (nr : r ≠ 0) (nb : b ≠ 0) (line : g.val e = r • (e+algebraMap F D b • w)) :
    (⁅g,point he⁆ : H.group) ∈ H.special ι ![e,w,z] := by
  apply rescale ι ((map_ne_zero (algebraMap F K)).mpr nb)
  rw [base]
  exact commutator_special ι base B he (by rw [H.mul_right,ew,zero_mul]) ze
    (by rw [H.mul_right,zw,zero_mul]) g nr line

end ACSP.Hermitian.Form
