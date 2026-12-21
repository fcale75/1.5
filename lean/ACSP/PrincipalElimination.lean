import ACSP.PrincipalHeckeValue

/-! # Elimination inside a principal congruence subgroup

Subtract multiples of the last row and then the middle row. The
diagonal pivots are integral units throughout. Thus the elementary
operations themselves remain in the prescribed level.
-/
namespace ACSP.Picard.Sim.Gauss
open Matrix Shear
open scoped Matrix
noncomputable section
variable {t q : ℕ} [Fact t.Prime] {I : Type} {g : GroupAt ℚ_[t] I}
local notation "F" => ℚ_[t]
local notation "O" => PadicInt.subring t
local notation "G" => GroupAt ℚ_[t] I
local notation "J" => fullLevel t I q
local notation "b" => (t:PadicInt.subring t)^(2*q+2)

theorem diagonal_unit (hg : g ∈ J) (v : I) (j : Fin 3) :
    ∃ u : (O)ˣ, blockMap v g j j = (u.val).val := by
  obtain ⟨X,h⟩ := (mem_full.mp hg).2 v
  have good : IsUnit (1 + (b) * X j j) := by
    apply residue_unit
    let r : O →+* ZMod t := PadicInt.toZMod
    change r (1 + (b) * X j j) ≠ 0
    rw [map_add,map_one,map_mul,map_pow,map_natCast,ZMod.natCast_self,
      zero_pow (by omega : 2*q+2 ≠ 0),zero_mul,add_zero]
    exact one_ne_zero
  refine ⟨good.unit,?_⟩
  change (g.2 v).val j j = _
  rw [good.unit_spec,h,entry_val]
  simp

theorem clear_coeff (hg : g ∈ J) {i j : Fin 3} (lt : i < j) (v : I) :
    ∃ y : O, blockMap v g i j + (b).val * y.val * blockMap v g j j = 0 := by
  obtain ⟨u,hu⟩ := diagonal_unit hg v j
  obtain ⟨X,h⟩ := (mem_full.mp hg).2 v
  refine ⟨-(X i j * u.inv),?_⟩
  have e : blockMap v g i j = (b).val * (X i j).val := by
    change (g.2 v).val i j = _
    rw [h,entry_val,Matrix.add_apply,Matrix.one_apply_ne lt.ne,zero_add]
    rfl
  have inv : u.inv.val * u.val.val = (1:F) := by rw [← Subring.coe_mul,u.inv_val,Subring.coe_one]
  rw [e,hu,Subring.coe_neg,Subring.coe_mul,mul_neg,neg_mul,mul_assoc,
    mul_assoc,inv,mul_one,add_neg_cancel]

theorem clear (hg : g ∈ J) {i j : Fin 3} (lt : i < j) :
    ∃ u ∈ upper F I, u * g ∈ J ∧
      (∀ v, blockMap v (u*g) i j = 0) ∧
      (∀ v l s, l ≠ i ∨ blockMap v g j s = 0 →
        blockMap v (u*g) l s = blockMap v g l s) := by
  choose y hy using clear_coeff hg lt
  let X (v : I) : Mat O := single i j (y v)
  let u := integral (O) (fun v => (invertible t (2*q+1) (X v)).unit)
  have eq (v) : (u.2 v).val = entry (b) (X v) := by
    change (O).subtype.mapMatrix (invertible t (2*q+1) (X v)).unit.val = _
    rw [IsUnit.unit_spec]
    rfl
  have val (v) : blockMap v u = 1 + single i j ((b).val * (y v).val) := by
    change (u.2 v).val = _
    rw [eq,entry_val]
    ext l s
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,
      Matrix.map_apply,X,Matrix.single_apply,Subring.subtype_apply]
    split_ifs <;> simp
  have row (v) (l s : Fin 3) : blockMap v (u*g) l s = blockMap v g l s +
      if i = l then (b).val * (y v).val * blockMap v g j s else 0 := by
    rw [map_mul,val,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply]
    by_cases h : i = l <;> simp [Matrix.mul_apply,Matrix.single_apply,ite_mul,h]
  have mem : u ∈ J := mem_full.mpr ⟨⟨0,by simp [u,integral]⟩,fun v => ⟨X v,eq v⟩⟩
  refine ⟨u,mem_upper.mpr ⟨rfl,fun v => ?_⟩,(J).mul_mem mem hg,?_,?_⟩
  · constructor
    · intro l s sl
      change s < l at sl
      change blockMap v u l s = 0
      rw [val,Matrix.add_apply,Matrix.one_apply_ne sl.ne',Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl,rfl⟩ := h
        exact (lt_asymm lt sl).elim
      exact zero_add _
    intro l
    change blockMap v u l l = 1
    rw [val,Matrix.add_apply,Matrix.one_apply_eq,Matrix.single_apply]
    simp [show ¬(i = l ∧ j = l) from fun e => lt.ne (e.1.trans e.2.symm)]
  · intro v
    rw [row,ite_eq_left rfl]
    exact hy v
  intro v l s h
  rw [row]
  rcases h with ne|zero
  · simp [Ne.symm ne]
  simp [zero]

theorem lower (hg : g ∈ J) :
    ∃ u ∈ upper F I, u*g ∈ J ∧ ∀ v i j, i < j → blockMap v (u*g) i j = 0 := by
  obtain ⟨u,hu,a,x,_⟩ := clear hg (show (0:Fin 3) < 2 by decide)
  obtain ⟨w,hw,c,y,wy⟩ := clear a (show (1:Fin 3) < 2 by decide)
  obtain ⟨z,hz,d,e,ze⟩ := clear c (show (0:Fin 3) < 1 by decide)
  refine ⟨z*(w*u),(upper _ _).mul_mem hz ((upper _ _).mul_mem hw hu),?_⟩
  rw [mul_assoc,mul_assoc]
  refine ⟨d,fun v i j lt => ?_⟩
  have cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e v
  · exact (ze v 0 2 (.inr (y v))).trans ((wy v 0 2 (.inl (by decide))).trans (x v))
  exact (ze v 1 2 (.inl (by decide))).trans (y v)

end
end ACSP.Picard.Sim.Gauss
