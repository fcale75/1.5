import ACSP.WeilParameter

/-!
# One integral square root at every odd place

Fix the first symplectic plane pointwise and rotate every other
plane by a quarter turn. This also works at the auxiliary place.
The rotation commutes with the two Heisenberg operators translating
the first plane, so it fixes the sum of the two translated balls.
-/
namespace ACSP.Sp.ReflectionRoot
open Matrix Parameter
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [Field P] (i : I)

def first (i : I) : Matrix I I P := diagonal (Pi.single i 1)

theorem idempotent : first (P := P) i * first i = first i := by
  rw [first,diagonal_mul_diagonal]
  apply congrArg
  funext j
  by_cases e : j = i <;> simp [e]

theorem orthogonal : first (P := P) i * (1 - first i) = 0 := by
  rw [Matrix.mul_sub,Matrix.mul_one,idempotent,sub_self]

theorem reverse : (1 - first (P := P) i) * first i = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,idempotent,sub_self]

theorem complement : (1 - first (P := P) i) * (1 - first i) = 1 - first i := by
  rw [Matrix.mul_sub,Matrix.mul_one,reverse,sub_zero]

def turn (i : I) : GroupSp I P :=
  let A := first (P := P) i
  let B := 1 - A
  ⟨fromBlocks A B (-B) A,by
    have a : Aᵀ = A := diagonal_transpose _
    have b : Bᵀ = B := by rw [show B = 1 - A from rfl,transpose_sub,transpose_one,a]
    rw [SymplecticGroup.fromBlocks_mem_iff,a,transpose_neg,b,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.neg_mul]
    unfold B A
    rw [orthogonal,reverse,idempotent,complement,sub_neg_eq_add,add_sub_cancel]
    exact ⟨rfl,rfl,rfl⟩⟩

theorem square :
    ((turn i : GroupSp I P)^2).val =
      fromBlocks (first i - (1 - first i)) 0 0 (first i - (1 - first i)) := by
  rw [pow_two]
  let A := first (P := P) i
  let B := 1 - A
  let g := fromBlocks A B (-B) A
  change g * g = _
  unfold g B A
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_neg,Matrix.neg_mul,orthogonal,reverse,complement,idempotent,
    neg_zero,zero_add,← sub_eq_add_neg]
  rw [add_comm (-(1 - first i : Matrix I I P)),← sub_eq_add_neg]

theorem integral (O : Subring P) (j l : I ⊕ I) : (turn i : GroupSp I P).val j l ∈ O := by
  have a (m n : I) : (first i : Matrix I I P) m n ∈ O := by
    simp only [first,diagonal_apply,Pi.single_apply]
    split_ifs <;> simp
  have b (m n : I) : (1 - first i : Matrix I I P) m n ∈ O := by
    apply O.sub_mem _ (a m n)
    rw [Matrix.one_apply]
    split <;> simp
  rcases j with j|j <;> rcases l with l|l
  · exact a j l
  · exact b j l
  · exact O.neg_mem (b j l)
  · exact a j l

def shift (i : I) (t : P) : Vec I P := Sum.elim 0 (Pi.single i t)

theorem fixed (t : P) : act (turn i) (shift i t) = shift i t := by
  have a : first i *ᵥ (Pi.single i t : I → P) = Pi.single i t := by
    rw [first,diagonal_mulVec_single,Pi.single_eq_same,one_mul]
  change fromBlocks (first i) (1 - first i) (-(1 - first i)) (first i) *ᵥ
    Sum.elim (0 : I → P) (Pi.single i t : I → P) = Sum.elim (0 : I → P) (Pi.single i t : I → P)
  rw [fromBlocks_mulVec]
  let y : I → P := Pi.single i t
  change Sum.elim (first i *ᵥ (0 : I → P) + (1 - first i) *ᵥ y)
    ((-(1 - first i)) *ᵥ (0 : I → P) + first i *ᵥ y) = Sum.elim (0 : I → P) y
  unfold y
  rw [mulVec_zero,mulVec_zero,sub_mulVec,one_mulVec,a,sub_self,zero_add,zero_add]

variable {k : Type} [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    {ψ : Multiplicative P →* kˣ} {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}

theorem fixes_pair (M : Weil.Model P (I → P) ω) (cov : Covariant lc ω)
    (φ : Test k I P) (ball : ω (turn i) φ = φ) (t : P) :
    ω (turn i) (M.difference (S lc (shift i t) 0 φ)) =
      M.difference (S lc (shift i t) 0 φ) := by
  have eq : ω (turn i) (S lc (shift i t) 0 φ) = S lc (shift i t) 0 φ := by
    rw [← LinearEquiv.mul_apply,cov,fixed,LinearEquiv.mul_apply,ball]
  simp only [Weil.Model.difference,LinearMap.add_apply,LinearEquiv.coe_coe,
    LinearMap.id_apply,map_add,M.central_action,eq]

end
end ACSP.Sp.ReflectionRoot
