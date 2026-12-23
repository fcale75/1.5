import ACSP.HurwitzLiftProjection

/-! # The remaining rank at 5

The space of solutions for W maps onto that for Y. Its kernel is
two copies of the cubic line, since any two values there satisfy
the relations. Thus both relation matrices have the same rank.
-/
namespace ACSP.Hurwitz.Large
open Words Presentation Module groupCohomology
noncomputable section

variable {k : Type} [Field k] {L W V : Rep.{0} k H}
    [CharP k 2]

omit [CharP k 2] in
theorem solution_dimension (U : Rep.{0} k H) [FiniteDimensional k U] :
    finrank k (stack U).range + finrank k (stack U).ker = 2 * finrank k U := by
  rw [LinearMap.finrank_range_add_finrank_ker,finrank_pi_fintype,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,show Fintype.card Gen = 2 by decide]

theorem cubic_line (t : k) (root : t^2+t+1 = 0)
    (mult : ∀ i : Gen, ∀ v : L, L.ρ (PresentedGroup.of i) v = t • v) :
    stack L = 0 := by
  have eq : (stack L).ker = ⊤ := by
    rw [stack_kernel,cubic_equations L t root mult,LinearMap.ker_zero]
  exact LinearMap.ker_eq_top.mp eq

theorem large_rank (b : ℕ → W) (h : Columns64 b)
    (p : W →ₗ[k] V) (eq : ∀ g x, p (W.ρ g x) = V.ρ g (p x))
    (onto : Function.Surjective p)
    (j : L →ₗ[k] W) (act : ∀ g x, j (L.ρ g x) = W.ρ g (j x))
    (inj : Function.Injective j) (ker : p.ker = j.range)
    (t : k) (root : t^2+t+1 = 0)
    (mult : ∀ i : Gen, ∀ v : L, L.ρ (PresentedGroup.of i) v = t • v)
    (e : V →ₗ[k] k) (unit : e (p (b 0)) = 1)
    (away : ∀ i < 252, 4 ≤ i → e (p (b i)) = 0)
    (u : Basis (Fin 64) k W) (v : Basis (Fin 63) k V)
    (rank : (matrix V v).rank = 62)
    (detect : (differenceAtZero V e).ker = (cob V).range)
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0) :
    (matrix W u).rank = 62 ∧ finrank k (H1 W) = 2 ∧
    Function.Surjective (project p eq) := by
  let : FiniteDimensional k W := Module.Finite.of_basis u
  let : FiniteDimensional k V := Module.Finite.of_basis v
  let : FiniteDimensional k L := Module.Finite.of_injective j inj
  obtain ⟨x,zero,one⟩ := detected b h (e.comp p) unit away
  have sur := project_surjective p eq onto e detect x zero one
  have all := cubic_line t root mult
  have dim := (project p eq).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,project_exact p eq j act ker all,
    LinearMap.finrank_range_of_inj (project_injective j act inj)] at dim
  have line := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,ker,LinearMap.finrank_range_of_inj inj] at line
  have a := solution_dimension V
  have d := solution_dimension W
  have f := solution_dimension L
  rw [← BaseField.matrix_stack V v] at a
  rw [← BaseField.matrix_stack W u] at d
  have zr : (stack L).range = ⊥ := by rw [all,LinearMap.range_zero]
  rw [zr,finrank_bot] at f
  have r : (matrix W u).rank = 62 := by omega
  have un : ∀ w : W, W.ρ A w = w → W.ρ B w = w → w = 0 := by
    intro w ha hb
    have pw : p w = 0 := free _ (by rw [← eq,ha]) (by rw [← eq,hb])
    obtain ⟨y,rfl⟩ := show w ∈ j.range by rw [← ker]; exact LinearMap.mem_ker.mpr pw
    have ty : t • y = y := inj (by
      rw [← mult false,act]
      exact ha)
    have nt : t ≠ 1 := by
      intro e
      rw [e,one_pow,CharTwo.add_self_eq_zero,zero_add] at root
      exact one_ne_zero root
    have z : (t-1) • y = 0 := by rw [sub_smul,one_smul,ty,sub_self]
    rw [(smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr nt),map_zero]
  have q := rank_formula W u un
  rw [Fintype.card_fin] at q
  exact ⟨r,by omega,sur⟩

end
end ACSP.Hurwitz.Large
