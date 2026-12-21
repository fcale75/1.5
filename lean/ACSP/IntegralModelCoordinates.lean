import ACSP.PolynomialCongruences

/-! # Integral matrix models inside a common rational group

Use entries of the matrix and its inverse. This includes the inverse
determinant as a polynomial in the inverse entries. An integral point
is a rational point on which all these coordinates are integral. -/
namespace ACSP.Arithmetic.Principal
noncomputable section
variable {G Γ Δ T S : Type} [Group G] [Group Γ] [Group Δ]
    [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
    (i : Γ →* G) (j : Δ →* G)
    (A : Γ →* Module.End ℤ (T → ℤ)) (B : Δ →* Module.End ℤ (S → ℤ))

abbrev Positions (T : Type) := Bool × T × T

def entries (x : Γ) (a : Positions T) : ℤ :=
  A (if a.1 then x⁻¹ else x) (Pi.single a.2.2 1) a.2.1

theorem entries_test (n : ℕ+) (x : Γ) :
    x ∈ (subgroup A n).toSubgroup ↔
      ∀ a, (n.val : ℤ) ∣ entries A x a - entries A 1 a := by
  constructor
  · intro hx a
    let z := if a.1 then x⁻¹ else x
    have hz : z ∈ (subgroup A n).toSubgroup := by
      unfold z
      split
      · exact (subgroup A n).toSubgroup.inv_mem hx
      exact hx
    obtain ⟨y,e⟩ := (test A n z).mp hz a.2.2
    refine ⟨y a.2.1,?_⟩
    simp only [entries,inv_one,ite_self,map_one]
    have eq := congrFun e a.2.1
    rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul] at eq
    exact eq
  intro h
  apply (test A n x).mpr
  intro b
  choose y hy using fun a => h (false,a,b)
  refine ⟨y,funext fun a => ?_⟩
  rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul]
  have e := hy a
  simp only [entries,Bool.false_eq_true,↓reduceIte,map_one] at e
  exact e

structure IntegralModel (i : Γ →* G) (A : Γ →* Module.End ℤ (T → ℤ)) where
  injective : Function.Injective i
  coords : G → Positions T → ℚ
  agree : ∀ x, coords (i x) = rationalValues (entries A x)
  integral : ∀ g, (∀ a, ∃ z : ℤ, coords g a = z) → g ∈ i.range

variable {i j A B} (X : IntegralModel i A) (Y : IntegralModel j B)

def polynomialIn : Prop :=
  ∃ P : Positions S → MvPolynomial (Positions T) ℚ,
    ∀ g a, Y.coords g a = MvPolynomial.eval (X.coords g) (P a)

theorem IntegralModel.refines_of_polynomial (h : polynomialIn X Y) : refines i j A B := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨d,hd⟩ := common_denominator P
  intro n
  refine ⟨d*n,?_⟩
  intro x hx
  have diff (a : Positions S) : ∃ z : ℤ, Y.coords (i x) a - (entries B 1 a : ℚ) =
      (n.val : ℚ) * z := by
    have one : Y.coords (i 1) a = (entries B 1 a : ℚ) := by
      rw [map_one,← map_one j,Y.agree]
      rfl
    rw [← one,hP,hP,X.agree,X.agree]
    exact hd n _ _ ((entries_test A _ x).mp hx) a
  have mem : i x ∈ j.range := by
    apply Y.integral
    intro a
    obtain ⟨z,hz⟩ := diff a
    refine ⟨(n.val : ℤ)*z + entries B 1 a,?_⟩
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,← hz,sub_add_cancel]
  obtain ⟨y,hy⟩ := mem
  refine ⟨y,(entries_test B _ _).mpr ?_,hy.symm⟩
  intro a
  obtain ⟨z,hz⟩ := diff a
  rw [← hy,Y.agree,rationalValues] at hz
  exact ⟨z,by exact_mod_cast hz⟩

theorem IntegralModel.kernel_equiv (h : polynomialIn X Y) (k : polynomialIn Y X) :
    Nonempty ((projection A).ker ≃ₜ* (projection B).ker) :=
  common_kernel i j A B X.injective Y.injective
    (X.refines_of_polynomial Y h) (Y.refines_of_polynomial X k)

end
end ACSP.Arithmetic.Principal
