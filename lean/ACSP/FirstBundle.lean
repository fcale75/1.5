import ACSP.FrameSymmetricPower

/-! # Recovering the translate test from the stabilizer of a line bundle -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G H : Frame k X}

structure FirstBundle (k X : Type) [Field k] [AddCommGroup X] where
  functions : LocalFunctions k X
  N : Frame k X
  s : functions.sections N
  nz : ∃ x, s.val x ≠ 0
  square : ∀ a b, functions.Same (move N a * move N b) (move N (a+b) * N)
  regular_nsmul : ∀ n : ℕ, functions.RegularMap functions (fun x => n • x)
  regular_neg : functions.RegularMap functions Neg.neg
  symmetric : functions.Same (pullFrame N Neg.neg) N
  power : ∀ n : ℕ, functions.Same (multiple ((N*N)*(N*N)) n) (((N*N)*(N*N))^(n^2))

namespace FirstBundle
variable (D : FirstBundle k X)

abbrev M := (D.N*D.N)*(D.N*D.N)
abbrev Y := D.functions.sections D.M

theorem symmetric_M : D.functions.Same (pullFrame D.M Neg.neg) D.M :=
  D.functions.same_mul (D.functions.same_mul D.symmetric D.symmetric)
    (D.functions.same_mul D.symmetric D.symmetric)

theorem move_multiple (x : X) (h : D.functions.Same (move D.M x) D.M) (n : ℕ) :
    D.functions.Same (move (multiple D.M n) x) (multiple D.M n) := by
  have t (m : ℕ) : D.functions.Same (move D.M (m • x)) D.M := by
    induction m with
    | zero => rw [zero_smul,move_zero]; exact same_self _ _
    | succ m ih =>
      have eq : move D.M ((m+1 : ℕ) • x) = move (move D.M x) (m • x) := by
        ext u v
        simp [move,add_smul,add_assoc]
      rw [eq]
      exact (h.moved _).chain ih
  have eq : move (multiple D.M n) x =
      pullFrame (move D.M (n • x)) (fun y => n • y) := by
    ext u v
    simp [move,multiple,pullFrame,smul_add]
  rw [eq]
  exact (t n).pull (D.regular_nsmul n)

theorem pair_eq (trivial : ∀ x, D.functions.Same (move D.M x) D.M → x = 0)
    (a b c d : X) :
    D.functions.Same (move D.N a * move D.N b) (move D.N c * move D.N d) ↔ a+b = c+d := by
  constructor
  · intro h
    have tr := ((D.square a b).reverse.chain (h.chain (D.square c d))).cancel_right
    have m : D.functions.Same (move D.M (a+b)) (move D.M (c+d)) := by
      unfold M
      simp only [move_mul]
      exact D.functions.same_mul (D.functions.same_mul tr tr) (D.functions.same_mul tr tr)
    have eq (u v : X) : move (move D.M u) (-v) = move D.M (u-v) := by
      ext x y
      simp [move,sub_eq_add_neg,add_comm,add_left_comm]
    have e := m.moved (-(c+d))
    rw [eq,eq,sub_self,move_zero] at e
    exact sub_eq_zero.mp (trivial _ e)
  · intro h
    apply (D.square a b).chain
    rw [h]
    exact (D.square c d).reverse

variable {P B : Type} [AddCommGroup P] [AddCommGroup B] {φ : X →+ B}

def toRoot (trivial : ∀ x, D.functions.Same (move D.M x) D.M → x = 0)
    (faithful : ∀ x, φ x = 0 → x = 0)
    (embed : B →+ P) (inj : Function.Injective embed)
    (δ : X →+ P) (four : ∀ x, embed (φ x) = (4 : ℕ) • δ x) :
    Root k P φ where
  functions := D.functions
  N := D.N
  s := D.s
  nz := D.nz
  delta := δ
  pairs a b c d := by
    rw [D.pair_eq trivial,← map_add,← map_add]
    refine ⟨congrArg δ,fun e => sub_eq_zero.mp (faithful _ (inj ?_))⟩
    rw [four,map_sub,e,sub_self,smul_zero,map_zero]
  embed := embed
  inj := inj
  polar := four

end FirstBundle
end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
