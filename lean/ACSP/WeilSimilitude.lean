import ACSP.RowDescent

/-!
# Scaling the character coordinate in a polarized symplectic space

Coordinates are (u,y), with u acting by multiplication by a character
and y acting by translation. The map (u,y) ↦ (cu,y) has multiplier c.
-/
namespace ACSP.Sp.Parameter
open Matrix
noncomputable section
variable {I P : Type} [Field P]

def scale (c : Pˣ) : Vec I P →ₗ[P] Vec I P where
  toFun v := Sum.elim (c.val • (v ∘ Sum.inl)) (v ∘ Sum.inr)
  map_add' v w := by funext i; cases i <;> simp [mul_add]
  map_smul' a v := by funext i; cases i <;> simp [mul_left_comm]

theorem pair (c : Pˣ) (u y : I → P) :
    scale c (Sum.elim u y) = Sum.elim (c.val • u) y := rfl

theorem undo (c : Pˣ) (v : Vec I P) : scale c⁻¹ (scale c v) = v := by
  obtain ⟨u,y,rfl⟩ := Sp.split v
  rw [pair,pair,smul_smul,Units.inv_mul,one_smul]

theorem back (c : Pˣ) (v : Vec I P) : scale c (scale c⁻¹ v) = v := by
  simpa only [inv_inv] using undo c⁻¹ v

variable [Fintype I] [DecidableEq I]

theorem multiplier (c : Pˣ) (v w : Vec I P) :
    form (scale c v) (scale c w) = c.val * form v w := by
  obtain ⟨u,y,rfl⟩ := Sp.split v
  obtain ⟨a,b,rfl⟩ := Sp.split w
  rw [pair,pair,form_pair,form_pair,smul_dotProduct,dotProduct_smul]
  simp [mul_add]

def transfer (c : Pˣ) (g : GroupSp I P) : GroupSp I P :=
  let f := (scale c).comp ((Matrix.toLin' g.val).comp (scale c⁻¹))
  ⟨_,Hermitian.RowModel.symplectic_of_preserves f (by
    intro x y
    change form (scale c (act g (scale c⁻¹ x))) (scale c (act g (scale c⁻¹ y))) = _
    rw [multiplier,preserved,multiplier,← mul_assoc,Units.mul_inv,one_mul])⟩

theorem transfer_act (c : Pˣ) (g : GroupSp I P) (v : Vec I P) :
    act (transfer c g) v = scale c (act g (scale c⁻¹ v)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem cancel (c : Pˣ) (g : GroupSp I P) : transfer c⁻¹ (transfer c g) = g := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  change act (transfer c⁻¹ (transfer c g)) _ = act g _
  rw [transfer_act,transfer_act,inv_inv,undo,undo]

def change (c : Pˣ) : GroupSp I P ≃* GroupSp I P where
  toFun := transfer c
  invFun := transfer c⁻¹
  left_inv := cancel c
  right_inv g := by simpa only [inv_inv] using cancel c⁻¹ g
  map_mul' g h := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    change act (transfer c (g*h)) _ = act (transfer c g * transfer c h) _
    rw [transfer_act,act_mul,act_mul,transfer_act,transfer_act,undo]

theorem change_act (c : Pˣ) (g : GroupSp I P) (v : Vec I P) :
    act (change c g) (scale c v) = scale c (act g v) := by
  rw [show change c g = transfer c g from rfl,transfer_act,undo]

variable [TopologicalSpace P] [IsTopologicalRing P]

omit [Fintype I] [DecidableEq I] in
theorem continuous_scale (c : Pˣ) : Continuous (scale c : Vec I P → Vec I P) := by
  apply continuous_pi
  rintro (i|i)
  · exact continuous_const.mul (continuous_apply _)
  · exact continuous_apply _

theorem continuous_change (c : Pˣ) : Continuous (change c : GroupSp I P → GroupSp I P) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have h : Continuous (fun g : GroupSp I P => act (transfer c g) (Pi.single j 1) i) := by
    simp only [transfer_act]
    apply (continuous_apply i).comp
    apply (continuous_scale c).comp
    unfold act
    fun_prop
  have eq : Continuous (fun g : GroupSp I P => (transfer c g).val i j) := by
    simpa [act,mulVec_single,Matrix.col_apply] using h
  exact eq

end
end ACSP.Sp.Parameter
