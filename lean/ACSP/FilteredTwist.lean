import ACSP.MonodromyFrob

/-!
# Monodromy as a map to the inverse Tate twist

I indexes the embeddings of the maximal unramified subfield, and J
those of the local field. The only filtration information required
is Fil⁰ = D and Fil² = 0 at all embeddings. Thus every linear map
lowers the filtration by at most one. For N the Frobenius equation
is exactly the condition on a map D → D(-1).

The full faithfulness of semistable comparison and compatibility
with Tate twists are explicit inputs.
-/
namespace ACSP.TwoLines
open Matrix OddDivision
open scoped Matrix
noncomputable section
variable {K I J W : Type} [Field K] [Group W]

structure Filtered (K I J : Type) [Field K] where
  s : I → I
  φ : I → GL (Fin 2) K
  N : I → Two K
  relation : ∀ i, N (s i) * (φ i).val = (2:K) • ((φ i).val * N i)
  base : J → I
  Fil : J → ℤ → Submodule K (Fin 2 → K)
  low : ∀ j l, l ≤ 0 → Fil j l = ⊤
  high : ∀ j l, 1 < l → Fil j l = ⊥

def Filtered.Morphism (D : Filtered K I J) (n : ℕ) (T : I → Two K) : Prop :=
  (∀ i, T (D.s i) * (D.φ i).val = (2:K)^n • ((D.φ i).val * T i)) ∧
  (∀ i, T i * D.N i = D.N i * T i) ∧
  ∀ j l v, v ∈ D.Fil j l → (T (D.base j)) *ᵥ v ∈ D.Fil j (l - (n:ℤ))

theorem Filtered.monodromy (D : Filtered K I J) : D.Morphism 1 D.N := by
  refine ⟨fun i => by rw [pow_one,D.relation],fun i => rfl,?_⟩
  intro j l v hv
  by_cases h : l ≤ 1
  · rw [D.low _ _ (by omega)]
    exact Submodule.mem_top
  rw [D.high _ _ (by omega),Submodule.mem_bot] at hv
  rw [hv,Matrix.mulVec_zero]
  exact Submodule.zero_mem _

variable {L : Type} [NormedField L] [IsUltrametricDist L]
    {ρ : W →* GL (Fin 2) (order L)} {c : W →* (order L)ˣ}
    {D : Filtered L I J}

def Intertwines (ρ : W →* GL (Fin 2) (order L)) (c : W →* (order L)ˣ)
    (n : ℕ) (A : Two L) : Prop :=
  ∀ g, A * (generic ρ g).val = (c g).val.val^n • ((generic ρ g).val * A)

theorem Intertwines.mul {n m : ℕ} {A B : Two L}
    (a : Intertwines ρ c n A) (b : Intertwines ρ c m B) :
    Intertwines ρ c (n+m) (A*B) := by
  intro g
  rw [Matrix.mul_assoc,b,Matrix.mul_smul,← Matrix.mul_assoc,a,Matrix.smul_mul,
    Matrix.mul_assoc,smul_smul,pow_add,mul_comm ((c g).val.val^m)]

structure Comparison (ρ : W →* GL (Fin 2) (order L)) (c : W →* (order L)ˣ)
    (D : Filtered L I J) where
  image : ℕ → Two L → I → Two L
  full : ∀ n T, D.Morphism n T → ∃ A, Intertwines ρ c n A ∧ image n A = T
  zero : ∀ n, image n 0 = 0
  faithful : ∀ n A, Intertwines ρ c n A → image n A = 0 → A = 0
  comp : ∀ n m A B, Intertwines ρ c n A → Intertwines ρ c m B →
    image (n+m) (A*B) = image n A * image m B

theorem Comparison.twist [Finite I] [CharZero L] (C : Comparison ρ c D)
    (nz : D.N ≠ 0) (unit : ∀ g, 2 ∣ (c g).val - 1) : TwistedPair ρ := by
  obtain ⟨A,map,eq⟩ := C.full 1 D.N D.monodromy
  refine twist_matrix ρ c unit A ?_ ?_ (fun g => by simpa only [pow_one] using map g)
  · intro h
    exact nz (eq.symm.trans (h ▸ C.zero 1))
  · apply C.faithful _ _ (map.mul map)
    rw [C.comp _ _ _ _ map map,eq]
    exact funext (square_zero D.s D.φ D.N D.relation)

end
end ACSP.TwoLines
