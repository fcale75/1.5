import ACSP.AllTranslations
import ACSP.PolynomialTranslations

/-!
# Density of rational unitary translations at a split prime

At the first embedding the two entries adjacent to the diagonal are
independent, since y and its conjugate are the sum and difference of
two independent ground-field parameters. The remaining entry has a
free trace-zero summand.
-/
namespace ACSP.QuasiSplit
open Matrix
open scoped Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 3) (Fin 3)
local notation "SL" => Matrix.SpecialLinearGroup (Fin 3)
variable {E : Type} [Field E]

variable {P : Type} [Field P] (α : E →+* P)

theorem map_flag (b : Bool) (x y z : E) :
    Matrix.SpecialLinearGroup.map α (flag b x y z) = flag b (α x) (α y) (α z) := by
  apply Subtype.ext
  ext i j
  change α ((flag b x y z).val i j) = _
  cases b <;> fin_cases i <;> fin_cases j <;> simp [flag]

variable [TopologicalSpace P] [IsTopologicalRing P]

omit [IsTopologicalRing P] in
theorem flag_ct {U : Type} [TopologicalSpace U] (b : Bool) {x y z : U → P}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun t => flag b (x t) (y t) (z t)) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  cases b <;> fin_cases i <;> fin_cases j <;> simp [flag] <;> fun_prop

variable [CharZero P] [StarRing E] {F : Type} [Field F] [Algebra F E]

set_option maxHeartbeats 800000 in
theorem dense_translations (sc : ∀ t : F, star (algebraMap F E t) = algebraMap F E t)
    (dense : DenseRange (fun t : F => α (algebraMap F E t)))
    {c J : E} (nc : c ≠ 0) (nj : J ≠ 0) (hj : star J = -J)
    (S : Subgroup (SL P)) (cl : IsClosed (S : Set (SL P)))
    (mem : ∀ b y z, star z = -z → Matrix.SpecialLinearGroup.map α (translate b c y z) ∈ S)
    (g : SL P) : g ∈ S := by
  refine all_flags ?_ g
  intro b x y z
  let f (q : P × P × P) :=
    let a := q.1 + q.2.1 * α J
    let d := q.1 - q.2.1 * α J
    flag b (-α c * d) a (q.2.2 * α J - α c * a * d / 2)
  have ct : Continuous f := by
    unfold f
    simp only [div_eq_mul_inv]
    apply flag_ct <;> fun_prop
  have full (q : P × P × P) : f q ∈ S := by
    apply (dense.prodMap (dense.prodMap dense)).induction_on (p := fun u => f u ∈ S) q
      (cl.preimage ct)
    rintro ⟨r,s,t⟩
    let ι := algebraMap F E
    have m := mem b (ι r + ι s * J) (ι t * J) (by
      rw [star_mul,hj,sc,neg_mul,mul_comm])
    rw [translate,map_flag,star_add,star_mul,hj,sc,sc,mul_comm (-J),mul_neg,← sub_eq_add_neg] at m
    simp only [map_mul,map_neg,map_add,map_sub,map_div₀,map_ofNat] at m
    exact m
  have u : α c ≠ 0 := (map_ne_zero α).mpr nc
  have v : α J ≠ 0 := (map_ne_zero α).mpr nj
  let d := -x / α c
  have plus : (y+d)/2 + ((y-d)/2 / α J) * α J = y := by
    rw [div_mul_cancel₀ _ v]
    ring
  have minus : (y+d)/2 - ((y-d)/2 / α J) * α J = d := by
    rw [div_mul_cancel₀ _ v]
    ring
  have m := full ((y+d)/2,(y-d)/2 / α J,(z+α c*y*d/2) / α J)
  dsimp only [f] at m
  rwa [plus,minus,div_mul_cancel₀ _ v,add_sub_cancel_right,
    show -α c * d = x by unfold d; field_simp] at m

end
end ACSP.QuasiSplit
