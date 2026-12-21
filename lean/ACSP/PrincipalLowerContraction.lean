import ACSP.PrincipalElimination

/-! # Contraction of the lower part of a principal subgroup -/
namespace ACSP.Picard.Sim.Gauss
open Matrix Shear
open scoped Matrix
noncomputable section
variable {t q : ℕ} [Fact t.Prime] {I : Type} {g : GroupAt ℚ_[t] I}
local notation "F" => ℚ_[t]
local notation "O" => PadicInt.subring t
local notation "G" => GroupAt ℚ_[t] I
local notation "J" => fullLevel t I q
local notation "b" n => (t:PadicInt.subring t)^(2*n+2)

theorem lower_part (hg : g ∈ J) :
    ∃ u ∈ upper F I, ∃ d : Torus F I, diag d ∈ J ∧ ∃ h ∈ J, g = u * diag d * h ∧
      h.1 = 1 ∧ (∀ v i, blockMap v h i i = 1) ∧ (∀ v i j, i < j → blockMap v h i j = 0) := by
  obtain ⟨u,hu,mem,tri⟩ := lower hg
  let l := u*g
  choose a ha using diagonal_unit mem
  let d : Torus F I := (l.1,fun v i => Units.map (O).subtype.toMonoidHom (a v i))
  have hd (v i) : (d.2 v i).val = blockMap v l i i := (ha v i).symm
  have deep : diag d ∈ J := by
    refine mem_full.mpr ⟨(mem_full.mp mem).1,fun v => ?_⟩
    obtain ⟨X,hX⟩ := (mem_full.mp mem).2 v
    refine ⟨diagonal (fun i => X i i),?_⟩
    change (diagGL (d.2 v)).val = _
    rw [diagGL_val,entry_val]
    ext i j
    by_cases ij : i = j
    · subst j
      rw [diagonal_apply_eq,hd]
      change ((u*g).2 v).val i i = _
      rw [hX,entry_val]
      simp
    simp [ij,Matrix.one_apply_ne ij]
  let h := (diag d)⁻¹*l
  have coord (v i j) : blockMap v h i j = ((d.2 v i)⁻¹).val * blockMap v l i j := by
    change ((diagGL (d.2 v))⁻¹ * l.2 v).val i j = _
    rw [← map_inv,Units.val_mul,diagGL_val,diagonal_mul]
    rfl
  refine ⟨u⁻¹,(upper F I).inv_mem hu,d,deep,h,(J).mul_mem ((J).inv_mem deep) mem,?_,?_,?_,?_⟩
  · change g = u⁻¹ * diag d * ((diag d)⁻¹ * (u*g))
    group
  · change l.1⁻¹ * l.1 = 1
    exact inv_mul_cancel _
  · intro v i
    rw [coord,← hd,Units.inv_mul]
  intro v i j lt
  rw [coord,show blockMap v l i j = 0 from tri v i j lt,mul_zero]

def shrink (t : ℕ) [Fact t.Prime] (I : Type) (n : ℕ) : Torus ℚ_[t] I :=
  (1,fun _ i => (primeUnit t ^ (2*n+2)) ^ i.val)

theorem contract_lower (hg : g ∈ J) (one : g.1 = 1) (unit : ∀ v i, blockMap v g i i = 1)
    (tri : ∀ v i j, i < j → blockMap v g i j = 0) (n : ℕ) :
    diag (shrink t I n) * g * (diag (shrink t I n))⁻¹ ∈ fullLevel t I n := by
  let e := shrink t I n
  have nz : (b n).val ≠ 0 := by
    rw [Subring.coe_pow,Subring.coe_natCast]
    exact pow_ne_zero _ (padic_nz t)
  refine mem_full.mpr ⟨⟨0,by simp [one,diag,shrink]⟩,fun v => ?_⟩
  apply principal_entry nz
  intro i j
  change (b n).val⁻¹ * ((diagGL (e.2 v) * g.2 v * (diagGL (e.2 v))⁻¹).val - 1) i j ∈ O
  rw [Matrix.sub_apply,diag_conj]
  change (b n).val⁻¹ * ((e.2 v i).val * blockMap v g i j * ((e.2 v j)⁻¹).val - _) ∈ O
  rcases lt_trichotomy i j with lt|rfl|lt
  · simp [tri v i j lt,Matrix.one_apply_ne lt.ne]
  · rw [unit,mul_one,Units.mul_inv,Matrix.one_apply_eq,sub_self,mul_zero]
    exact (O).zero_mem
  have h : (e.2 v i).val * ((e.2 v j)⁻¹).val = (b n).val ^ (i.val-j.val) := by
    rw [← Units.val_mul]
    change (((primeUnit t ^ (2*n+2))^i.val *
      ((primeUnit t ^ (2*n+2))^j.val)⁻¹)).val = _
    rw [← pow_sub _ (show j.val ≤ i.val from lt.le),Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val,Subring.coe_pow,Subring.coe_natCast]
    rfl
  rw [Matrix.one_apply_ne lt.ne',sub_zero,mul_right_comm,h,
    show i.val-j.val = (i.val-j.val-1)+1 by omega,pow_succ' (b n).val,mul_assoc,inv_mul_cancel_left₀ nz]
  refine (O).mul_mem ((O).pow_mem (b n).property _) ?_
  obtain ⟨X,hX⟩ := (mem_full.mp hg).2 v
  change (g.2 v).val i j ∈ O
  rw [hX]
  exact ( ((1 : Mat O) + (b q) • X) i j).property

end
end ACSP.Picard.Sim.Gauss
