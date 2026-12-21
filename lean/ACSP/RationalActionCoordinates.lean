import ACSP.ModelAbelianization

/-! # Changing the rational basis in an arithmetic group

For an additive automorphism in rational coordinates, the new entries
are rational linear combinations of the old ones. This works for the
entries of both the operator and its inverse. -/
namespace ACSP.Arithmetic.Principal
noncomputable section
open MvPolynomial

variable {G W T S U : Type} [Group G] [AddCommGroup W]
    [Fintype T] [DecidableEq T] [DecidableEq S]

def expressedBy (x : G → T → ℚ) (y : G → S → ℚ) : Prop :=
  ∃ P : S → MvPolynomial T ℚ, ∀ g a, y g a = eval (x g) (P a)

omit [Group G] [Fintype T] [DecidableEq T] [DecidableEq S] in
theorem expressedBy.trans {x : G → T → ℚ} {y : G → S → ℚ} {z : G → U → ℚ}
    (h : expressedBy x y) (k : expressedBy y z) : expressedBy x z := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := k
  refine ⟨fun a => bind₁ P (Q a),fun g a => ?_⟩
  rw [hQ,show y g = fun i => eval (x g) (P i) from funext (hP g)]
  exact (eval₂Hom_bind₁ (RingHom.id ℚ) (x g) P (Q a)).symm

variable (ρ : G → W ≃+ W) (b : W ≃+ (T → ℚ)) (c : W ≃+ (S → ℚ))

def actionInBasis (g : G) : (T → ℚ) ≃+ (T → ℚ) := (b.symm.trans (ρ g)).trans b

def actionEntries (g : G) (a : Positions T) : ℚ :=
  actionInBasis ρ b (if a.1 then g⁻¹ else g) (Pi.single a.2.2 1) a.2.1

omit [DecidableEq S] in
theorem rational_expansion (L : (T → ℚ) ≃+ (S → ℚ)) (x : T → ℚ) (i : S) :
    L x i = ∑ j, x j * L (Pi.single j 1) i := by
  have e : (∑ j, x j • (Pi.single j 1 : T → ℚ)) = x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ j, x j • (Pi.single j 1 : T → ℚ)) i := by rw [e]
    _ = _ := by simp only [map_sum,map_rat_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem action_change :
    expressedBy (actionEntries ρ b) (actionEntries ρ c) := by
  let L := b.symm.trans c
  let R := c.symm.trans b
  refine ⟨fun a => ∑ i, (∑ j, C (R (Pi.single a.2.2 1) j) * X (a.1,i,j)) *
    C (L (Pi.single i 1) a.2.1),?_⟩
  intro g a
  let u := if a.1 then g⁻¹ else g
  have e : actionEntries ρ c g a =
      L (actionInBasis ρ b u (R (Pi.single a.2.2 1))) a.2.1 := by
    simp [actionEntries,actionInBasis,L,R,u]
  rw [e,rational_expansion]
  simp only [map_sum,map_mul,eval_C,eval_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [rational_expansion (actionInBasis ρ b u)]
  rfl

end
end ACSP.Arithmetic.Principal
