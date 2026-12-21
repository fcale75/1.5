import ACSP.NormAxis

/-!
# A nonidentity axis element is noncentral

Reflect in a line having nonzero coordinates at i and j. The
reflection moves the j-th basis vector to a vector with nonzero
i-th coordinate. A nonidentity axis element fixes only the former.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module Form

variable {F D I : Type*} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [CharZero D] [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
    {i j : I}

theorem mixing_line (ne : i ≠ j) :
    ∃ v : I → D, v i ≠ 0 ∧ v j ≠ 0 ∧ (B.hermitian d).h v v ≠ 0 := by
  let H := B.hermitian d
  let e := Pi.basisFun D I i
  let f := Pi.basisFun D I j
  have cross : H.h e f = 0 := by
    rw [show H.h e f = _ from B.pair_axis d j e]
    simp [e,Pi.basisFun_apply,ne.symm]
  have ff : H.h f f ≠ 0 := by
    rw [show H.h f f = _ from B.pair_axis d j f]
    simp [f,Pi.basisFun_apply]
  by_cases good : H.h (e+f) (e+f) ≠ 0
  · exact ⟨e+f,by simp [e,f,Pi.basisFun_apply,ne],by simp [e,f,Pi.basisFun_apply,ne.symm],good⟩
  have zero : H.h (e+f) (e+f) = 0 := not_ne_iff.mp good
  have rev : H.h f e = 0 := by rw [H.symm e f,cross,star_zero]
  simp only [H.add,H.add_right,cross,rev,add_zero,zero_add] at zero
  refine ⟨e+(f+f),by simp [e,f,Pi.basisFun_apply,ne],
    by simp [e,f,Pi.basisFun_apply,ne.symm],?_⟩
  change H.h _ _ ≠ 0
  have eq : H.h (e+(f+f)) (e+(f+f)) = 3 * H.h f f := by
    simp only [H.add,H.add_right,cross,rev,eq_neg_of_add_eq_zero_left zero]
    noncomm_ring
  rw [eq]
  exact mul_ne_zero (by norm_num) ff

theorem moves_basis (ne : i ≠ j) :
    ∃ g : (B.hermitian d).group, g.val (Pi.basisFun D I j) i ≠ 0 := by
  obtain ⟨v,vi,vj,hv⟩ := B.mixing_line d ne
  refine ⟨point hv,?_⟩
  have h : (B.hermitian d).h (Pi.basisFun D I j) v ≠ 0 := by
    rw [(B.hermitian d).symm v _,pair_axis]
    exact star_ne_zero.mpr (mul_ne_zero vj ((d j).isUnit.map (algebraMap F D)).ne_zero)
  rw [point_apply,Form.flip,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [show (Pi.basisFun D I j) i = 0 by simp [Pi.basisFun_apply,ne],sub_zero]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero h (inv_ne_zero hv))) vi

theorem axis_noncentral (ne : i ≠ j) {u : unitary D} (hu : u ≠ 1) :
    B.axis d i u ∉ Subgroup.center (B.hermitian d).group := by
  obtain ⟨g,hg⟩ := B.moves_basis d ne
  let e := Pi.basisFun D I j
  have fix : (B.axis d i u).val e = e := by
    rw [axis_formula]
    simp [e,Pi.basisFun_apply,ne]
  intro hc
  have eq := congrArg (fun a : (B.hermitian d).group => a.val e i)
    (Subgroup.mem_center_iff.mp hc g)
  change g.val ((B.axis d i u).val e) i = (B.axis d i u).val (g.val e) i at eq
  rw [fix,axis_apply,ite_eq_left rfl] at eq
  have one : star u.val = 1 := mul_left_cancel₀ hg (eq.symm.trans (mul_one _).symm)
  exact hu (Subtype.ext (star_injective (one.trans (show (1:D) = star (1:D) by simp))))

end ACSP.Hermitian.QuaternionModel
