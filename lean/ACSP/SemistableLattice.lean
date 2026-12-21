import ACSP.InverseCyclotomic
import ACSP.IntegralModelReduction

/-! # Semistable comparison before the choice of a stable lattice

The comparison uses only maps to twists. The change of lattice conjugates
the Galois action and the lifted maps by the same matrix.
-/
namespace ACSP.TwoLines
open Matrix OddDivision FiniteIdeles Hecke
open scoped Matrix
noncomputable section
local notation "L" => PadicAlgCl 2
variable {K G I J : Type} [Field K] [Group G] [TopologicalSpace G]

def TateMap (π : Galois K →* GL (Fin 2) L) (n : ℕ) (A : Two L) : Prop :=
  ∀ g, A * (π g).val = ((cyclo₂ K g)⁻¹).val ^ n • ((π g).val * A)

structure TateComparison (π : Galois K →* GL (Fin 2) L) (D : Filtered L I J) where
  image : ℕ → Two L → I → Two L
  full : ∀ n T, D.Morphism n T → ∃ A, TateMap π n A ∧ image n A = T
  zero : ∀ n, image n 0 = 0
  faithful : ∀ n A, TateMap π n A → image n A = 0 → A = 0
  comp : ∀ n m A B, TateMap π n A → TateMap π m B →
    image (n+m) (A*B) = image n A * image m B

def NonzeroMonodromy (π : Galois K →* GL (Fin 2) L) : Prop :=
  ∃ (I J : Type) (_ : Finite I) (D : Filtered L I J),
    D.N ≠ 0 ∧ Nonempty (TateComparison π D)

def matrixTransport (b : GL (Fin 2) L) : Two L ≃ₐ[L] Two L where
  toFun A := b.val * A * (b⁻¹).val
  invFun A := (b⁻¹).val * A * b.val
  left_inv A := by dsimp only; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,one_mul,Matrix.mul_assoc,Units.inv_mul,mul_one]
  right_inv A := by dsimp only; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.mul_inv,one_mul,Matrix.mul_assoc,Units.mul_inv,mul_one]
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  map_mul' A B := by simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left]
  commutes' x := by
    rw [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,mul_one,Matrix.smul_mul,Units.mul_inv]

variable {ρ : G →* GL (Fin 2) (PadicAlgCl 2)} (M : Hecke.IntegralModel ρ)
    (j : Galois K →* G)

theorem tateMap_iff (n : ℕ) (A : Two L) :
    TateMap (ρ.comp j) n (matrixTransport M.b A) ↔
    Intertwines (M.τ.comp j) (inverseTate K) n A := by
  have eq (g : Galois K) :
      matrixTransport M.b (generic (M.τ.comp j) g).val = (ρ.comp j g).val := by
    change M.b.val * ((order L).subtype.mapMatrix (M.τ (j g)).val) * (M.b⁻¹).val = _
    rw [M.conj,Units.val_mul,Units.val_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Units.mul_inv,one_mul,Matrix.mul_assoc,Units.mul_inv,mul_one]
    rfl
  unfold TateMap Intertwines
  apply forall_congr'
  intro g
  rw [inverseTate_val,← eq,← map_mul,← map_mul,← map_smul,(matrixTransport M.b).injective.eq_iff]

theorem NonzeroMonodromy.special (h : NonzeroMonodromy (ρ.comp j)) :
    Special (M.τ.comp j) := by
  obtain ⟨I,J,fin,D,nz,⟨T⟩⟩ := h
  let E := matrixTransport M.b
  refine ⟨I,J,fin,D,inverseTate K,nz,inverseTate_mod,⟨⟨fun n A => T.image n (E A),?_,?_,?_,?_⟩⟩⟩
  · intro n X hx
    obtain ⟨A,ha,eq⟩ := T.full n X hx
    refine ⟨E.symm A,(tateMap_iff M j _ _).mp ?_,?_⟩
    · change TateMap _ _ (E (E.symm A))
      rwa [E.apply_symm_apply]
    · simpa only [E.apply_symm_apply] using eq
  · intro n
    rw [map_zero,T.zero]
  · intro n A ha eq
    apply E.injective
    rw [map_zero]
    exact T.faithful n _ ((tateMap_iff M j n A).mpr ha) eq
  · intro n m A B ha hb
    rw [map_mul]
    exact T.comp n m _ _ ((tateMap_iff M j n A).mpr ha) ((tateMap_iff M j m B).mpr hb)

end
end ACSP.TwoLines
