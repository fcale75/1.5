import ACSP.HeisenbergShears

/-!
# The Heisenberg law and the action of Sp₄

The central term in a product is the alternating pairing in
reverse order. Conjugation by the complementary symplectic group
acts on the four coordinates and fixes the central parameter.
-/
namespace ACSP.Sp.Jacobi
open Matrix Slices Shear
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

theorem element_mul (v w : Four P) (t r : P) :
    element v t * element w r = element (v+w) (t+r+form w v) := by
  apply ext_pack
  intro a u b
  rw [act_mul,element_apply,element_apply,element_apply,smul_add]
  have e : form (u + b • w) v = form u v + b * form w v := by
    rw [form,add_dotProduct,smul_dotProduct]; rfl
  have h : form u (v + w) = form u v + form u w := by
    rw [form,mulVec_add,dotProduct_add]; rfl
  rw [e,h]
  congr 1
  · ring
  abel

theorem normalize (g : GroupSp (Fin 2) P) (v : Four P) (t : P) :
    complement P g * element v t = element (act g v) t * complement P g := by
  apply ext_pack
  intro a u b
  rw [act_mul,act_mul,element_apply,complement_apply,complement_apply,element_apply,preserved]
  unfold act
  rw [mulVec_add,mulVec_smul]

theorem modulations (j : Fin 3) (t : P) :
    ∃ (v : Four P) (r : P), block v r = Shear.row 0 j t ∧ ∀ u : Space P, shift v u = u := by
  fin_cases j
  · refine ⟨0,t+t,?_,fun u => Subtype.ext ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [block,left,right,Shear.row,dotProduct]
    funext i; fin_cases i <;> simp [shift,right] <;> rfl
  · refine ⟨Sum.elim ![t,0] 0,0,?_,fun u => Subtype.ext ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [block,left,right,Shear.row,dotProduct]
    funext i; fin_cases i <;> simp [shift,right] <;> rfl
  refine ⟨Sum.elim ![0,t] 0,0,?_,fun u => Subtype.ext ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [block,left,right,Shear.row,dotProduct]
  funext i; fin_cases i <;> simp [shift,right] <;> rfl

end
end ACSP.Sp.Jacobi
