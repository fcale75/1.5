import ACSP.RegularFrames
import ACSP.PrimeSectionProducts

/-! # Recovering the bundle from the vanishing subspaces

The scalar relating two evaluations is only defined pointwise at first.
Around x divide by any section nonzero at x. This proves regularity
in local frames without choosing one section nonzero everywhere. -/
namespace ACSP.Arithmetic.HamiltonSplit
noncomputable section
namespace LocalFunctions
variable {k X : Type} [Field k] [AddCommGroup X] (R : LocalFunctions k X)
    {F : Frame k X}

theorem same_of_kernels (free : ∀ x, ∃ s : R.sections F, s.val x ≠ 0) (a b : X)
    (eq : (fun x => (R.value F (x+a)).ker) = (fun x => (R.value F (x+b)).ker)) :
    R.Same (move F a) (move F b) := by
  have scalar (x : X) : ∃ c : kˣ, ∀ s : R.sections F, s.val (x+b) = c.val * s.val (x+a) := by
    apply equal_vanishing (R.value F (x+b)) (R.value F (x+a))
    intro s
    rw [← LinearMap.mem_ker,← LinearMap.mem_ker,congrFun eq x]
  choose c hc using scalar
  refine ⟨c,fun x => ?_⟩
  obtain ⟨s,hs⟩ := free (x+a)
  apply R.cancel x _ _ ((R.shift s a).property x)
    (mul_ne_zero (move F a x x).ne_zero hs)
  convert (R.shift s b).property x using 1
  ext y
  change (move F a x y).val * s.val (y+a) *
    (move F b x y * c y / move F a x y).val = (move F b x y).val * s.val (y+b)
  rw [hc y s,mul_right_comm,← Units.val_mul,mul_div_cancel,Units.val_mul,mul_assoc]

/-- Data on the first factor. The class of a translate of N minus
the class of N is λ(a). The test for pairs is the Picard group law
for tensor products of two translates of N. -/
structure Root (k P : Type) [Field k] [AddCommGroup P] {B X : Type}
    [AddCommGroup B] [AddCommGroup X] (φ : X →+ B) where
  functions : LocalFunctions k X
  N : Frame k X
  s : functions.sections N
  nz : ∃ x, s.val x ≠ 0
  delta : X →+ P
  pairs : ∀ a b c d, functions.Same (move N a * move N b) (move N c * move N d) ↔
    delta a + delta b = delta c + delta d
  embed : B →+ P
  inj : Function.Injective embed
  polar : ∀ d, embed (φ d) = (4 : ℕ) • delta d

end LocalFunctions
end
end ACSP.Arithmetic.HamiltonSplit
