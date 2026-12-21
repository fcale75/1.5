import ACSP.WeilFromCovariance

/-!
# The integral ball is spherical

Integral translations force constancy on the lattice and integral
modulations force support there. On even test functions the value
at zero is unchanged. This removes the possible scalar.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

variable {O : Subring P}

omit [TopologicalSpace P] [IsTopologicalRing P] in
theorem lattice_inv {g : GroupSp I P} (h : ∀ i j, g.val i j ∈ O)
    (m : Vec I P) (hm : m ∈ lattice O) : act g⁻¹ m ∈ lattice O := by
  have j : ∀ a b, J I P a b ∈ O := by
    rintro (a|a) (b|b) <;> simp [J,Matrix.one_apply] <;> split <;> simp
  have mul {A : Matrix (I ⊕ I) (I ⊕ I) P} (a : ∀ i l, A i l ∈ O)
      {v : Vec I P} (b : v ∈ lattice O) : A *ᵥ v ∈ lattice O := by
    intro i
    exact O.sum_mem fun t _ => O.mul_mem (a i t) (b t)
  change ((-J I P) * g.valᵀ * J I P) *ᵥ m ∈ lattice O
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact mul (fun i l => O.neg_mem (j i l)) (mul (fun i l => h l i) (mul j hm))

theorem SelfDual.characterize (sd : SelfDual O ψ) (f : Test k I P) (one : f.val 0 = 1)
    (fix : Theta.Fixed (lattice O) (op lc) f) : Ball O f := by
  constructor
  · intro x h
    have e := fix (Sum.elim (0 : I → P) x) (by
      rintro (i|i)
      · exact O.zero_mem
      exact h i)
    have w := congrArg (fun g : Test k I P => g.val x) e
    simpa [op,apply_pair,one] using w.symm
  intro x ne
  by_contra nx
  apply ne
  intro i
  apply sd.detect
  intro b hb
  let v : I → P := Pi.single i b
  have e := fix (Sum.elim v (0 : I → P)) (by
    rintro (j|j)
    · by_cases p : j = i
      · simpa [v,p] using hb
      simp [v,Pi.single_eq_of_ne p]
    exact O.zero_mem)
  have w := congrArg (fun g : Test k I P => g.val x) e
  have q : (ψ (.ofAdd (x i * b)) : k) * f.val x = f.val x := by
    simpa only [op,apply_pair,smul_zero,sub_zero,zero_add,v,single_dotProduct,mul_comm b] using w
  exact Units.ext (mul_right_cancel₀ nx (q.trans (one_mul _).symm))

variable [CharP k 2] [CharZero P]

theorem Covariant.spherical (cov : Covariant lc ω) (nt : ∃ t, ψ (.ofAdd t) ≠ 1)
    (sd : SelfDual O ψ) (half : (2:P)⁻¹ ∈ O) (ball : Ball O φ)
    (g : GroupSp I P) (h : ∀ i j, g.val i j ∈ O) : ω g φ = φ := by
  have fix := sd.fixed lc half ball
  have fixed : Theta.Fixed (lattice O) (op lc) (ω g φ) := by
    intro m hm
    have e := fix _ (lattice_inv h m hm)
    have a := congrArg (ω g) e
    unfold op at a ⊢
    rw [← LinearEquiv.mul_apply,cov,← act_mul,mul_inv_cancel,act_one,LinearEquiv.mul_apply] at a
    exact a
  have one := cov.origin nt ball.one ball.reflect g φ ball.reflect
  have b := sd.characterize _ (one.trans ball.one) fixed
  apply Subtype.ext
  funext x
  by_cases hx : ∀ i, x i ∈ O
  · rw [b.1 x hx,ball.1 x hx]
  rw [b.2 x hx,ball.2 x hx]

end
end ACSP.Sp.Parameter
