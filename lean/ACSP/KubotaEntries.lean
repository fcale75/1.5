import ACSP.RankOneWeyl

/-! # The lower row on the symplectic plane -/
namespace ACSP.Kubota
noncomputable section
variable {K : Type} [Field K]

open Matrix Sp
local notation "G" => GroupSp (Fin 1) K
local notation "i₀" => (Sum.inl 0 : Fin 1 ⊕ Fin 1)
local notation "i₁" => (Sum.inr 0 : Fin 1 ⊕ Fin 1)

def A (g : G) := g.val i₀ i₀
def B (g : G) := g.val i₀ i₁
def C (g : G) := g.val i₁ i₀
def D (g : G) := g.val i₁ i₁

theorem det (g : G) : A g * D g - B g * C g = 1 := by
  have h := congrArg (fun m => m i₁ i₀) (SymplecticGroup.mem_iff'.mp g.property)
  simp [Matrix.mul_apply,Fintype.sum_sum_type,J] at h
  unfold A B C D
  linear_combination h

theorem C_mul (g h : G) : C (g*h) = C g * A h + D g * C h := by
  change (g.val * h.val) i₁ i₀ = _
  simp [Matrix.mul_apply,Fintype.sum_sum_type,A,C,D]

theorem D_mul (g h : G) : D (g*h) = C g * B h + D g * D h := by
  change (g.val * h.val) i₁ i₁ = _
  simp [Matrix.mul_apply,Fintype.sum_sum_type,B,C,D]

theorem plucker (g h k : G) :
    C (g*h) * C (h*k) = C g * C k + C h * C (g*h*k) := by
  simp only [C_mul,D_mul]
  linear_combination C g * C k * det h

theorem reverse_entry (g h : G) :
    C (g*h) * D h - D (g*h) * C h = C g := by
  rw [C_mul,D_mul]
  linear_combination C g * det h

theorem upper_det {g : G} (z : C g = 0) : A g * D g = 1 := by
  simpa only [z,mul_zero,sub_zero] using det g

open Classical in
def X (g : G) : Kˣ :=
  if h : C g = 0 then Units.mk0 (D g) (right_ne_zero_of_mul ((upper_det h).trans_ne one_ne_zero))
  else Units.mk0 (C g) h

theorem X_upper {g : G} (z : C g = 0) : (X g).val = D g := by simp [X,z]
theorem X_lower {g : G} (z : C g ≠ 0) : (X g).val = C g := by simp [X,z]

theorem X_one : X (1 : G) = 1 := by
  apply Units.ext
  rw [X_upper]
  · exact Matrix.one_apply_eq _
  exact Matrix.one_apply_ne (by simp)

theorem left_upper {g : G} (z : C g = 0) (h : G) : X (g*h) = X g * X h := by
  apply Units.ext
  rw [Units.val_mul,X_upper z]
  by_cases t : C h = 0
  · rw [X_upper t,X_upper (by rw [C_mul,z,t]; ring),D_mul,z,zero_mul,zero_add]
  have nz : D g ≠ 0 := right_ne_zero_of_mul ((upper_det z).trans_ne one_ne_zero)
  rw [X_lower t,X_lower (by rw [C_mul,z,zero_mul,zero_add]; exact mul_ne_zero nz t),
    C_mul,z,zero_mul,zero_add]

theorem right_upper {g h : G} (z : C h = 0) (t : C g ≠ 0) :
    X (g*h) * X h = X g := by
  have nz : A h ≠ 0 := left_ne_zero_of_mul ((upper_det z).trans_ne one_ne_zero)
  apply Units.ext
  rw [Units.val_mul,X_upper z,X_lower t,
    X_lower (by rw [C_mul,z,mul_zero,add_zero]; exact mul_ne_zero t nz),
    C_mul,z,mul_zero,add_zero,mul_assoc,upper_det z,mul_one]

theorem product_upper {g h : G} (t : C g ≠ 0) (u : C h ≠ 0) (z : C (g*h) = 0) :
    X g = -(X (g*h) * X h) := by
  apply Units.ext
  rw [Units.val_neg,Units.val_mul,X_lower t,X_lower u,X_upper z]
  simpa [z] using (reverse_entry g h).symm

end
end ACSP.Kubota
