import ACSP.IsotropicPair

/-! # Isotropic test vectors and the orthogonal complement of a pair -/
namespace ACSP.Hermitian.Isotropic
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {x y : V} {p q : D}

def Nondeg (H : Form D V) : Prop := ∀ z, (∀ v, H.h v z = 0) → z = 0

theorem zero_left (H : Form D V) (z : V) : H.h 0 z = 0 := by
  simpa using H.mul (0 : D) z z

theorem zero_right (H : Form D V) (z : V) : H.h z 0 = 0 := by
  rw [H.symm,zero_left,star_zero]

theorem partner (nd : Nondeg H) (nx : x ≠ 0) : ∃ w, H.h w x = 1 := by
  obtain ⟨v,hv⟩ : ∃ v, H.h v x ≠ 0 := by
    by_contra! h
    exact nx (nd x h)
  exact ⟨(H.h v x)⁻¹ • v,by rw [H.mul,inv_mul_cancel₀ hv]⟩

variable [CharZero D]

theorem adjust (hx : H.h x x = 0) {v : V} (vx : H.h v x = 1) :
    ∃ y, H.h y y = 0 ∧ H.h y x = 1 ∧ ∀ z, H.h x z = 0 → H.h y z = H.h v z := by
  let a := H.h v v / 2
  have ha : H.h v v = a + star a := by
    by_cases h : H.h v v = 0
    · simp [a,h]
    exact (Form.halfParameter h).norm
  have eq (z : V) : H.h (v - a • x) z = H.h v z - a * H.h x z := by rw [H.sub_left,H.mul]
  refine ⟨v - a • x,?_,?_,fun z hz => by rw [eq,hz,mul_zero,sub_zero]⟩
  · rw [H.sub_right,eq,H.mul_right,eq,hx,mul_zero,sub_zero,vx,reverse vx,one_mul,mul_one,
      ha,add_sub_cancel_left,sub_self]
  rw [eq,hx,mul_zero,sub_zero,vx]

theorem common (nd : Nondeg H) (hx : H.h x x = 0) (nx : x ≠ 0)
    {z : V} (nz : z ≠ 0) (xz : H.h x z = 0) :
    ∃ y, H.h y y = 0 ∧ H.h y x = 1 ∧ H.h y z ≠ 0 := by
  obtain ⟨v,hv⟩ := partner nd nx
  suffices step : ∃ w, H.h w x = 1 ∧ H.h w z ≠ 0 by
    obtain ⟨w,wx,wz⟩ := step
    obtain ⟨y,hy,yx,eq⟩ := adjust hx wx
    exact ⟨y,hy,yx,(eq z xz).symm ▸ wz⟩
  by_cases e : H.h v z = 0
  · obtain ⟨u,hu⟩ := partner nd nz
    refine ⟨v + (u - H.h u x • v),?_,?_⟩
    · rw [H.add,H.sub_left,H.mul,hv,mul_one,sub_self,add_zero]
    rw [H.add,H.sub_left,H.mul,e,mul_zero,sub_zero,zero_add,hu]
    exact one_ne_zero
  exact ⟨v,hv,e⟩

theorem sees (nd : Nondeg H) (hx : H.h x x = 0) (nx : x ≠ 0) {z : V} (nz : z ≠ 0) :
    ∃ v, H.h v v = 0 ∧ H.h v z ≠ 0 := by
  by_cases xz : H.h x z = 0
  · obtain ⟨v,hv,_,ne⟩ := common nd hx nx nz xz
    exact ⟨v,hv,ne⟩
  exact ⟨x,hx,xz⟩

omit [CharZero D] in
theorem decompose (hx : H.h x x = 0) (hy : H.h y y = 0) (xy : H.h x y = 1) (v : V) :
    ∃ w, H.h w x = 0 ∧ H.h w y = 0 ∧ v = w + H.h v y • x + H.h v x • y := by
  refine ⟨v - H.h v x • y - H.h v y • x,?_,?_,by abel⟩
  · rw [H.sub_left,H.sub_left,H.mul,H.mul,hx,reverse xy,mul_one,mul_zero,sub_self,sub_zero]
  rw [H.sub_left,H.sub_left,H.mul,H.mul,hy,xy,mul_one,mul_zero,sub_zero,sub_self]

end
end ACSP.Hermitian.Isotropic
