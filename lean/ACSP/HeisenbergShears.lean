import ACSP.ComplementaryPairs

/-!
# Writing the Heisenberg elements as a shear and a translation

Write v = (x,y) for the two complementary pairs. On the slice
(1,u) the argument changes to u − y and the additive phase is
c(t + 2 ⟨x,u⟩ − ⟨x,y⟩). This fixes the sign of the central parameter.
-/
namespace ACSP.Sp.Jacobi
open Matrix Shear Slices
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

abbrev Space (P : Type*) [Field P] := Slice 0 (1:P)

def left (v : Four P) := v ∘ Sum.inl
def right (v : Four P) := v ∘ Sum.inr
def free (u : Space P) : Fin 2 → P := fun i => u.val i.succ

def shift (v : Four P) (u : Space P) : Space P :=
  ⟨u.val - ![0,right v 0,right v 1],by simp [u.property]⟩

def phase (c : P) (v : Four P) (t : P) (u : Space P) : P :=
  c * (t + 2 * (left v ⬝ᵥ free u) - (left v ⬝ᵥ right v))

def block (v : Four P) (t : P) : Mat P :=
  !![t - (left v ⬝ᵥ right v),left v 0,left v 1;
      left v 0,0,0;
      left v 1,0,0]

theorem symmetric (v : Four P) (t : P) : (block v t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem phase_trace (c : P) (v : Four P) (t : P) (u : Space P) :
    trace (point c u.val * block v t) = phase c v t u := by
  simp [trace,Matrix.mul_apply,point,block,Fin.sum_univ_three,phase,dotProduct,Fin.sum_univ_two,
    u.property,free]
  ring

def translation (v : Four P) : GL (Fin 3) P :=
  slide (basePoint P) (shift v (basePoint P))

theorem translation_eq (v : Four P) (u : Space P) :
    translation v = slide u (shift v u) := by
  apply Units.ext
  change 1 + delta _ (shift v (basePoint P)) = 1 + delta u (shift v u)
  have eq (x : Space P) : (shift v x).val - x.val = -![0,right v 0,right v 1] := by
    unfold shift
    dsimp
    abel
  rw [delta,delta,eq,eq]

theorem translation_matrix (v : Four P) :
    (translation v).val = !![1,-right v 0,-right v 1; 0,1,0; 0,0,1] ∧
    (translation v).inv = !![1,right v 0,right v 1; 0,1,0; 0,0,1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [translation,slide,delta,shift,basePoint,first,one_apply]

def element (v : Four P) (t : P) : GroupSp (Fin 3) P :=
  upper (block v t) (symmetric v t) * levi (translation v)

theorem element_apply (v : Four P) (t a : P) (u : Four P) (b : P) :
    act (element v t) (pack a u b) = pack (a + form u v + t*b) (u + b • v) b := by
  rw [element,act_mul,pack,levi_apply,upper_act,(translation_matrix v).1,
    (translation_matrix v).2,pack,pair_formula]
  have h : (!![1,right v 0,right v 1; 0,1,0; 0,0,1]ᵀ *ᵥ ![b,u (.inr 0),u (.inr 1)]) =
      ![b,b*right v 0+u (.inr 0),b*right v 1+u (.inr 1)] := by
    ext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,mul_comm]
  rw [h]
  funext j
  rcases j with j|j
  · fin_cases j <;> simp [dotProduct,Fin.sum_univ_two,block,left,right]
    ring
  fin_cases j <;> simp [right,add_comm]

end
end ACSP.Sp.Jacobi
