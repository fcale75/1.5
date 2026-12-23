import ACSP.HurwitzCoefficientBasis

/-! # The ranks over the finite coefficient fields

The simple rows give the lower bound after restriction of scalars.
The solutions realizing each coefficient at zero also descend, since
their relation equations hold on the underlying additive group.
-/
namespace ACSP.Hurwitz.BaseField
open Words Machine Presentation BinaryMinor Module groupCohomology
noncomputable section

variable {k : Type} [Field k] [Algebra F k] {V : Rep.{0} k H}
    [Module F V] [IsScalarTower F k V] {d r : ℕ}
    (c : Basis (Fin r) F k) (b : Basis (Fin d) k V)

theorem coefficient_lift (hd : 0 < d) (hr : r ≤ d*r) (p : ℕ)
    (hp : p = 3 ∨ p = 5) (deg : Formula.degree p = r)
    (a : Action (binary V) (data p) (readBits (expanded c b))) :
    ∀ y, ∃ z : (stack V).ker, b.coord ⟨0,hd⟩ (z.val false) = 0 ∧
      b.coord ⟨0,hd⟩ (z.val true) = y := by
  intro y
  obtain ⟨z,hz,hw⟩ := lift_origin (expanded c b) hr p hp deg a (c.equivFun y)
  have mem := LinearMap.mem_ker.mp z.property
  have m : stack V z.val = 0 := (DFunLike.congr_fun (same_stack V) z.val).symm.trans mem
  let w : (stack V).ker := ⟨z.val,LinearMap.mem_ker.mpr m⟩
  refine ⟨w,(coefficient_zero c b hd hr _).mp hz,c.equivFun.injective ?_⟩
  exact (expanded_origin c b hd hr (z.val true)).symm.trans hw

theorem coefficient_diag (hd : 0 < d) (hr : r ≤ d*r) (m : Data)
    (a : Action (binary V) m (readBits (expanded c b))) (h : diagonalOrigin m r = true) :
    ∀ y, ∃ v : V, b.coord ⟨0,hd⟩ (V.ρ A v - v) = y := by
  intro y
  obtain ⟨v,hv⟩ := diag_origin (expanded c b) hr _ a h (c.equivFun y)
  exact ⟨v,c.equivFun.injective ((expanded_origin c b hd hr (V.ρ A v - v)).symm.trans hv)⟩

theorem coefficient_same (hd : 0 < d) (hr : r ≤ d*r) (m : Data)
    (a : Action (binary V) m (readBits (expanded c b))) (h : sameOrigin m (d*r) r = true)
    (x : V) : b.coord ⟨0,hd⟩ (V.ρ A x) = b.coord ⟨0,hd⟩ (V.ρ B x) := by
  apply c.equivFun.injective
  rw [← expanded_origin c b hd hr,← expanded_origin c b hd hr]
  exact same_origin (expanded c b) hr _ a h x

theorem even (hd : 0 < d) (p : ℕ) (hp : p = 3 ∨ p = 5)
    (size : count p = d*r) (deg : Formula.degree p = r)
    (h : FullFormula (expanded c b) p) :
    (matrix V b).rank = d-1 ∧
    finrank k ((stack V).prod (originPair V (b.coord ⟨0,hd⟩))).range = d+1 ∧
    finrank k (H1 V) = 1 ∧
    (differenceAtZero V (b.coord ⟨0,hd⟩)).ker = (cob V).range := by
  let : FiniteDimensional k V := Module.Finite.of_basis b
  have hr : r ≤ d*r := Nat.le_mul_of_pos_left r hd
  have pos : 0 < r := by rw [← deg]; rcases hp with rfl|rfl <;> decide
  have a := full_action (expanded c b) p hp size h
  have free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0 :=
    full_free (expanded c b) p hp size a
  have low := full_lower (expanded c b) p hp size a
  rw [width,size,deg,coefficient_rank,Nat.mul_comm d r,
    ← Nat.mul_sub_one] at low
  have le := Nat.le_of_mul_le_mul_left low pos
  obtain ⟨same,diag⟩ := origin_checks p hp
  rw [size,deg] at same
  rw [deg] at diag
  have s := coefficient_same c b hd hr _ a same
  have t := coefficient_diag c b hd hr _ a diag
  have l := coefficient_lift c b hd hr p hp deg a
  have nv := finrank_eq_card_basis b
  rw [Fintype.card_fin] at nv
  have u := extra_rank (stack V) _ (two_values V _ s t l)
  rw [finrank_prod,finrank_self] at u
  have eq := matrix_stack V b
  obtain ⟨rank,ker⟩ := rank_and_kernel V _ free s l (by rw [finrank_self]; omega)
  rw [finrank_self] at rank
  have e := rank_formula V b free
  rw [Fintype.card_fin] at e
  exact ⟨by omega,u.trans (by omega),by omega,ker⟩

theorem simple (p : ℕ) (hp : p = 3 ∨ p = 5)
    (size : width p = d*r) (deg : Formula.degree p = r)
    (h : SimpleFormula (expanded c b) p) :
    (matrix V b).rank = d ∧ finrank k (H1 V) = 0 := by
  have a := simple_action (expanded c b) p hp size h
  have free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0 := by
    have f (n : ℕ) (b' : Basis (Fin n) F (binary V)) (hs : width p = n)
        (a' : Action (binary V) (simpleData p) (readBits b')) :
        ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0 := by
      subst n
      rcases hp with rfl|rfl
      · exact no_fixed b' fixed26 a'
      exact no_fixed b' fixed248 a'
    exact f _ (expanded c b) size a
  have rank (n : ℕ) (b' : Basis (Fin n) F (binary V)) (hs : width p = n)
      (h' : SimpleFormula b' p) : (matrix (binary V) b').rank = n := by
    subst n
    rcases hp with rfl|rfl
    · exact (simple_three b' h').1
    exact (simple_five b' h').1
  have eq := rank _ (expanded c b) size h
  rw [coefficient_rank,Nat.mul_comm d r] at eq
  have pos : 0 < r := by rw [← deg]; rcases hp with rfl|rfl <;> decide
  have e := rank_formula V b free
  rw [Fintype.card_fin] at e
  have m := Nat.eq_of_mul_eq_mul_left pos eq
  exact ⟨m,by omega⟩

end
end ACSP.Hurwitz.BaseField
