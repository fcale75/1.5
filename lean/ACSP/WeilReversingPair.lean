import ACSP.ThetaSquareOrbit
import ACSP.ThetaLattice
import ACSP.TransvectionAction

/-! The matrix with rows (a,b) and (b,-a) squares to -1 when
a²+b² = -1. On two copies it reverses the sum of the symplectic forms. -/
namespace ACSP.Sp.Parameter
open Matrix Weil RankOne
noncomputable section
variable {I P k : Type} [Field P] [Field k]
    {O : Subring P} {ψ : Multiplicative P →* kˣ}

def reversal (a b : P) : Vec I P × Vec I P →+ Vec I P × Vec I P where
  toFun x := (a • x.1 + b • x.2, b • x.1 - a • x.2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,smul_add,Prod.mk_add_mk,Prod.mk.injEq]
    constructor <;> abel

variable {a b : P}
local notation "V" => Vec I P

theorem reversal_square (norm : a^2 + b^2 = -1) (x : V × V) :
    reversal a b (reversal a b x) = -x := by
  apply Prod.ext <;> funext i <;>
    simp only [reversal,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.fst_neg,Prod.snd_neg,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.neg_apply]
  · linear_combination x.1 i * norm
  · linear_combination x.2 i * norm

theorem reversal_lattice (ha : a ∈ O) (hb : b ∈ O) (norm : a^2 + b^2 = -1) :
    Set.image (reversal a b (I := I)) (lattice O ×ˢ lattice O) = lattice O ×ˢ lattice O := by
  have into (x : V × V) (hx : x ∈ lattice O ×ˢ lattice O) :
      reversal a b x ∈ lattice O ×ˢ lattice O :=
    ⟨fun i => O.add_mem (O.mul_mem ha (hx.1 i)) (O.mul_mem hb (hx.2 i)),
     fun i => O.sub_mem (O.mul_mem hb (hx.1 i)) (O.mul_mem ha (hx.2 i))⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr into) (fun x hx => ?_)
  refine ⟨reversal a b (-x), into _ ⟨fun i => O.neg_mem (hx.1 i),fun i => O.neg_mem (hx.2 i)⟩,?_⟩
  rw [reversal_square norm,neg_neg]

variable [Fintype I] [DecidableEq I]

theorem reversal_act (g : GroupSp I P) (x : V × V) :
    Prod.map (act g) (act g) (reversal a b x) =
      reversal a b (Prod.map (act g) (act g) x) := by
  simp [reversal,act_add,act_sub,act_smul]

theorem reversal_form (norm : a^2 + b^2 = -1) (x y : V × V) :
    form (reversal a b x).1 (reversal a b y).1 + form (reversal a b x).2 (reversal a b y).2 =
      form y.1 x.1 + form y.2 x.2 := by
  rw [skew y.1,skew y.2]
  simp only [reversal,AddMonoidHom.coe_mk,ZeroHom.coe_mk,form_add,form_sub,form_smul,
    form_add_r,form_sub_r,form_smul_r]
  linear_combination (form x.1 y.1 + form x.2 y.2) * norm

theorem reversal_phase (ha : a ∈ O) (hb : b ∈ O) (norm : a^2 + b^2 = -1) :
    Theta.ReversePhase (Theta.twoPhase (phase ψ)) (lattice O ×ˢ lattice O)
      (reversal a b (I := I)) where
  onto := reversal_lattice ha hb norm
  swap x y := by
    simp only [Theta.twoPhase,phase,← map_mul,← ofAdd_add,← add_div,reversal_form norm]

end
end ACSP.Sp.Parameter
