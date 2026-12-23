import ACSP.HurwitzExtendedCohomology

/-! # The origin conditions over an arbitrary extension

One solution over the smaller field with origin values (0,1)
gives all pairs (0,y) over the larger field. The same argument
works for the diagonal pairs given by coboundaries.
-/
namespace ACSP.Hurwitz.Extension
open Words Presentation Module groupCohomology
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {V : Rep.{0} k H} {W : Rep.{0} K H} {n : ℕ}
    (b : Basis (Fin n) k V) (c : Basis (Fin n) K W)

variable (o : Fin n)

theorem origin_coord (x : V) :
    c.coord o (embed b c x) = algebraMap k K (b.coord o x) :=
  coordinate b c x o

theorem extend_same (h : Compatible b c)
    (s : ∀ x : V, b.coord o (V.ρ A x) = b.coord o (V.ρ B x))
    (x : W) : c.coord o (W.ρ A x) = c.coord o (W.ρ B x) := by
  suffices e : (c.coord o).comp (W.ρ A) = (c.coord o).comp (W.ρ B) from
    DFunLike.congr_fun e x
  apply c.ext
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← basis_vector b c i,
    ← action b c h,← action b c h,origin_coord,origin_coord,s]

theorem extend_diag (h : Compatible b c)
    (s : ∀ y, ∃ x : V, b.coord o (V.ρ A x - x) = y) :
    ∀ y, ∃ x : W, c.coord o (W.ρ A x - x) = y := by
  intro y
  obtain ⟨v,hv⟩ := s 1
  refine ⟨y • embed b c v,?_⟩
  rw [map_smul,← smul_sub,← action b c h,← map_sub,map_smul,origin_coord,hv,map_one,
    smul_eq_mul,mul_one]

theorem extend_lift (h : Compatible b c)
    (s : ∀ y, ∃ z : (stack V).ker, b.coord o (z.val false) = 0 ∧ b.coord o (z.val true) = y) :
    ∀ y, ∃ z : (stack W).ker, c.coord o (z.val false) = 0 ∧ c.coord o (z.val true) = y := by
  intro y
  obtain ⟨z,hz,hw⟩ := s 1
  have m : embed b c ∘ z.val ∈ (stack W).ker := by
    rw [LinearMap.mem_ker]
    funext i
    change value W _ (words.get i) = 0
    rw [← word b c h]
    have e : value V z.val (words.get i) = 0 := congrFun (LinearMap.mem_ker.mp z.property) i
    rw [e,map_zero]
  refine ⟨⟨y • (embed b c ∘ z.val),Submodule.smul_mem _ y m⟩,?_,?_⟩
  · change c.coord o (y • embed b c (z.val false)) = 0
    rw [map_smul,origin_coord,hz,map_zero,smul_zero]
  change c.coord o (y • embed b c (z.val true)) = y
  rw [map_smul,origin_coord,hw,map_one,smul_eq_mul,mul_one]

theorem even (h : Compatible b c)
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0)
    (same : ∀ x : V, b.coord o (V.ρ A x) = b.coord o (V.ρ B x))
    (diag : ∀ y, ∃ x : V, b.coord o (V.ρ A x - x) = y)
    (lift : ∀ y, ∃ z : (stack V).ker, b.coord o (z.val false) = 0 ∧ b.coord o (z.val true) = y)
    (lo : (matrix V b).rank = n-1) :
    (matrix W c).rank = n-1 ∧
    finrank K ((stack W).prod (originPair W (c.coord o))).range = n+1 ∧
    finrank K (H1 W) = 1 ∧
    (differenceAtZero W (c.coord o)).ker = (cob W).range := by
  let : FiniteDimensional K W := Module.Finite.of_basis c
  have f := extended_free b c h free
  have s := extend_same b c o h same
  have t := extend_diag b c o h diag
  have l := extend_lift b c o h lift
  have u := extra_rank (stack W) _ (two_values W _ s t l)
  rw [finrank_prod,finrank_self] at u
  have e := rank_formula W c f
  rw [Fintype.card_fin] at e
  have a := (rank b c h).trans lo
  have m := BaseField.matrix_stack W c
  have nv := finrank_eq_card_basis c
  rw [Fintype.card_fin] at nv
  obtain ⟨_,ker⟩ := rank_and_kernel W _ f s l (by rw [finrank_self]; omega)
  have := o.isLt
  exact ⟨a,u.trans (by omega),by omega,ker⟩

end
end ACSP.Hurwitz.Extension
