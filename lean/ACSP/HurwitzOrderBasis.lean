import ACSP.HurwitzHamiltonPlane

/-! # The Hurwitz coordinates over a characteristic zero field -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open QuaternionAlgebra
open scoped Quaternion
noncomputable section
variable {K : Type} [Field K] [CharZero K] {a b : K}
local notation "D₀" => ℍ[K,a,b]

def vector (a b : K) (x y z w : K) : ℍ[K,a,b] :=
  ⟨x+w/2,y+w/2,z+w/2,w/2⟩

def transform (a b : K) : ℍ[K,a,b] ≃ₗ[K] ℍ[K,a,b] where
  toFun u := ⟨u.re-u.imK,u.imI-u.imK,u.imJ-u.imK,2*u.imK⟩
  invFun u := vector a b u.re u.imI u.imJ u.imK
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c u := by ext <;> simp <;> ring
  left_inv u := by ext <;> simp [vector]
  right_inv u := by ext <;> simp [vector]; ring

variable (O : Subring K)

def entries (O : Subring K) (u : D₀) : Prop :=
  u.re-u.imK ∈ O ∧ u.imI-u.imK ∈ O ∧ u.imJ-u.imK ∈ O ∧ 2*u.imK ∈ O

theorem vector_mem {x y z w : K} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) (hw : w ∈ O) :
    entries O (vector a b x y z w) := by
  have h := (transform a b).apply_symm_apply (⟨x,y,z,w⟩ : D₀)
  change ((transform a b) ((transform a b).symm ⟨x,y,z,w⟩)).re ∈ O ∧
    ((transform a b) ((transform a b).symm ⟨x,y,z,w⟩)).imI ∈ O ∧
    ((transform a b) ((transform a b).symm ⟨x,y,z,w⟩)).imJ ∈ O ∧
    ((transform a b) ((transform a b).symm ⟨x,y,z,w⟩)).imK ∈ O
  rw [h]
  exact ⟨hx,hy,hz,hw⟩

theorem decompose {u : D₀} (h : entries O u) :
    ∃ x ∈ O, ∃ y ∈ O, ∃ z ∈ O, ∃ w ∈ O, vector a b x y z w = u :=
  ⟨_,h.1,_,h.2.1,_,h.2.2.1,_,h.2.2.2,(transform a b).symm_apply_apply u⟩

theorem vector_mul (ha : a = -1) (hb : b = -1) (x y z w e f g l : K) :
    vector a b x y z w * vector a b e f g l =
    vector a b (x*e-y*f-z*g-y*g+z*f-y*l-w*g-w*l)
      (x*f+y*e-y*g+z*f+z*l+w*f-w*g)
      (x*g+z*e-y*g+z*f-y*l+z*l+w*f)
      (x*l+w*e+2*y*g-2*z*f+y*l-z*l-w*f+w*g+w*l) := by
  subst a b
  ext <;> simp only [re_mul,imI_mul,imJ_mul,imK_mul,vector] <;> ring

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
