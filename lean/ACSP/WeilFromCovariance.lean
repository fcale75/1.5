import ACSP.WeilFormulas

/-!
# The full local model from covariance alone

The upper shears give all quadratic monomials, including the mixed
terms. Thus they separate any two points distinct up to sign.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

variable [CharZero P]

omit [TopologicalSpace P] [IsTopologicalRing P] in
theorem monomial (a : P) (i j : I) :
    ∃ B : Matrix I I P, B.IsSymm ∧ ∀ x : I → P, (B *ᵥ x) ⬝ᵥ x / 2 = a * (x i * x j) := by
  let u : I → P := Pi.single i 1
  let v : I → P := Pi.single j 1
  refine ⟨a • (vecMulVec u v + vecMulVec v u),?_,fun x => ?_⟩
  · simp only [Matrix.IsSymm,transpose_smul,transpose_add,transpose_vecMulVec]
    rw [add_comm]
  simp only [smul_mulVec,add_mulVec,outer,smul_dotProduct,add_dotProduct,u,v,
    single_dotProduct,smul_eq_mul]
  ring

theorem asymmetric (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) (i : I) (one : φ.val 0 = 1) :
    ∃ (y : Test k I P) (x : I → P), y.val (-x) ≠ y.val x := by
  let x : I → P := Pi.single i 1
  have ne : x ≠ -x := by
    intro e
    have h := congrFun e i
    simp [x] at h
    exact (by norm_num : (1:P) ≠ -1) h
  let f := S lc (Sum.elim 0 x) 0 φ
  have z : f.val x = 1 := by simp [f,apply_pair,one]
  by_cases h : f.val (-x) = f.val x
  · obtain ⟨m,a,_,d,_,v⟩ := modulation lc nt ne
    refine ⟨op lc (Sum.elim a 0) f,x,?_⟩
    rw [v,Pi.mul_apply,Pi.mul_apply,h,z,mul_one,mul_one]
    exact d.symm
  exact ⟨f,x,h⟩

variable [CharP k 2]

theorem Covariant.distinguish (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (one : φ.val 0 = 1) (even : ∀ x, φ.val (-x) = φ.val x)
    (x y : I → P) (ne : x ≠ y) (neg : x ≠ -y) :
    ∃ g, ∃ m : (I → P) → k, IsLocallyConstant m ∧ m x ≠ m y ∧
      ∀ f, (ω g f).val = m * f.val := by
  have diff : ¬ ∀ i j, x i * x j = y i * y j :=
    fun h => (Projection.same_sign h).elim ne neg
  obtain ⟨i,bad⟩ := not_forall.mp diff
  obtain ⟨j,d⟩ := not_forall.mp bad
  obtain ⟨t,ht⟩ := nt
  let a := t / (x i * x j - y i * y j)
  obtain ⟨B,s,h⟩ := monomial a i j
  refine ⟨upper B s,fun z => (ψ (.ofAdd (a * (z i * z j))) : k),
    (lc.comp Units.val).comp_continuous
      (continuous_const.mul ((continuous_apply i).mul (continuous_apply j))),?_,?_⟩
  · intro e
    have p : ψ (.ofAdd (a * (x i * x j))) = ψ (.ofAdd (a * (y i * y j))) := Units.ext e
    have dif : a * (x i * x j) - a * (y i * y j) = t := by
      rw [← mul_sub]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr d)
    apply ht
    rw [← dif,ofAdd_sub,map_div,p,div_self']
  intro f
  funext z
  rw [cov.shear_formula ⟨t,ht⟩ one even,h,Pi.mul_apply]

def Covariant.model (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (i : I) (one : φ.val 0 = 1) (even : ∀ x, φ.val (-x) = φ.val x) :
    Weil.Model P (I → P) ω where
  val := (testFunctions _ _).subtype
  inj := Subtype.val_injective
  lc f := f.property.1
  cp f := f.property.2
  levi a := by
    obtain ⟨A,h⟩ := as_matrix a
    refine ⟨levi A,fun f => ?_⟩
    funext x
    exact (cov.levi_formula nt one even A f x).trans (congrArg f.val (h x))
  shear := cov.distinguish nt one even
  J := negation
  central := negation_central
  reflect := cov.inversion nt one
  asymmetric := asymmetric lc nt i one

end
end ACSP.Sp.Parameter
