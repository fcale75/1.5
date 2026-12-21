import ACSP.TorusLimit

/-!
# Contraction generates the full symplectic group

A nonzero column killed by the limiting matrix gives a full
one-parameter group of contracted transvections. Normality then
supplies every transvection, without a simplicity assumption.
-/
namespace ACSP.Sp
open Matrix Filter Topology Detection
open scoped Matrix

variable {P I : Type*} [Field P] [Fintype I] [DecidableEq I]

theorem move_column {x : I → P} (nx : x ≠ 0) (v : Vec I P) (nv : v ≠ 0) :
    ∃ u : GroupSp I P, act u (Sum.elim x 0) = v := by
  obtain ⟨y,z,rfl⟩ := split v
  have reach (w : I → P) (nw : w ≠ 0) :
      ∃ u : GroupSp I P, act u (Sum.elim x 0) = Sum.elim y w := by
    obtain ⟨B,hB,bx⟩ := symmetric_move x w nx
    obtain ⟨C,hC,cw⟩ := symmetric_move w (y-x) nw
    exact ⟨upper C hC * lower B hB,by
      rw [act_mul,lower_act,bx,add_zero,upper_act,cw,add_sub_cancel]⟩
  by_cases nz : z = 0
  · subst z
    have ny : y ≠ 0 := by
      rintro rfl
      exact nv (by ext (i|i) <;> rfl)
    obtain ⟨u,hu⟩ := reach x nx
    obtain ⟨D,hD,dy⟩ := symmetric_move y (-x) ny
    exact ⟨lower D hD * u,by rw [act_mul,hu,lower_act,dy,neg_add_cancel]⟩
  exact reach z nz

theorem normal_axis {H : Subgroup (GroupSp I P)} (normal : H.Normal)
    {x : I → P} (nx : x ≠ 0)
    (axis : ∀ a : P, upper (a • vecMulVec x x)
      ((show (vecMulVec x x).IsSymm from transpose_vecMulVec x x).smul a) ∈ H) : H = ⊤ := by
  apply generate
  intro v a
  by_cases zero : v = 0
  · exact ⟨1,H.one_mem,fun z => by simp [zero]⟩
  obtain ⟨u,hu⟩ := move_column nx v zero
  let B := -a • vecMulVec x x
  let sym := (show (vecMulVec x x).IsSymm from transpose_vecMulVec x x).smul (-a)
  let g := upper B sym
  let w : Vec I P := Sum.elim x 0
  have tr (z) : act g z = z + (a * form w z) • w := by
    obtain ⟨y,t,rfl⟩ := split z
    unfold g w
    rw [upper_act,form_pair,zero_dotProduct,add_zero]
    unfold B
    rw [smul_mulVec,outer,← mul_smul,neg_mul,mul_neg]
    ext (i|i) <;> simp
  refine ⟨u*g*u⁻¹,normal.conj_mem _ (axis _) u,fun z => ?_⟩
  have back : act u (act u⁻¹ z) = z := by rw [← act_mul,mul_inv_cancel,act_one]
  have pair : form v z = form w (act u⁻¹ z) := by
    rw [← preserved u w (act u⁻¹ z),back,show act u w = v from hu]
  rw [act_mul,act_mul,tr,pair]
  change act u w = v at hu
  unfold act at back hu ⊢
  rw [mulVec_add,mulVec_smul,back,hu]

variable [TopologicalSpace P] [IsTopologicalRing P]

theorem contracted_generate {A : GL I P} {D : Matrix I I P}
    (sym : A.val.IsSymm) (lim : Tendsto (fun n : ℕ => A.val^n) atTop (𝓝 D))
    (fix : A.val * D = D) {x : I → P} (nx : x ≠ 0) (kill : D *ᵥ x = 0) :
    Subgroup.closure (contracted (levi A)) = ⊤ := by
  apply normal_axis (normal_contractions sym lim fix) nx
  intro a
  let B := a • vecMulVec x x
  let h := (show (vecMulVec x x).IsSymm from transpose_vecMulVec x x).smul a
  have z : D * B * Dᵀ = 0 := by
    unfold B
    rw [Matrix.mul_smul,mul_vecMulVec,kill]
    simp
  have id : upper (D * B * Dᵀ) (conjugate_limit D B h) = 1 := by
    apply Subtype.ext
    change fromBlocks 1 (D * B * Dᵀ) 0 1 = _
    rw [z]
    exact fromBlocks_one
  have tend := upper_limit lim B h
  rw [id] at tend
  apply Subgroup.subset_closure
  intro U hU
  obtain ⟨n,hn⟩ := (tend.eventually hU).exists
  exact ⟨n,by rw [zpow_natCast]; exact hn⟩

end ACSP.Sp
