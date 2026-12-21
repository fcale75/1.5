import ACSP.RankOne
import ACSP.FrequencyExact

/-!
# A nonzero first diagonal entry determines the other shear actions

In Lemma 4.7, fix the central character and take coinvariants for the
modulations. These impose the character on the first row and column.
Every extension which occurs is determined by that row, by rank one.
Hence the partial and full spaces of relations are equal.
-/
namespace ACSP.Shear
open Frequency Matrix

variable {P k G H V : Type*} [Field P] [NeZero (2 : P)] [Field k] [IsAlgClosed k]
    [Group G] [Group H] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (ρ : G →* V ≃ₗ[k] V)

/-- An abstract parametrization of the shear subgroup by symmetric
matrices. Only the values on symmetric arguments are used. -/
structure Pairing (G : Type*) [Group G] (ψ : P → kˣ) where
  shear : Mat P → G
  char : Mat P → G →* kˣ
  formula : ∀ M (B : Mat P), B.IsSymm → char M (shear B) = ψ (trace (M * B))

variable (A : Pairing G ψ)

def Low : Prop :=
  ∀ χ : G →* kˣ, ∀ x : V, Occurs ρ χ x →
    ∃ M : Mat P, M.IsSymm ∧ M.rank ≤ 1 ∧ χ = A.char M

omit [IsAlgClosed k] in
theorem unique_extension (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ y, ψ y ≠ 1) (low : Low ρ A)
    {N : Mat P} (sym : N.IsSymm) (rank : N.rank ≤ 1) (r : Fin 3) (pivot : N r r ≠ 0)
    (i : H →* G) (rows : ∀ j a, ∃ h, i h = A.shear (row r j a))
    {χ : G →* kˣ} (same : χ.comp i = (A.char N).comp i) {x : V} (freq : Occurs ρ χ x) :
    χ = A.char N := by
  obtain ⟨M,sm,bound,rfl⟩ := low χ x freq
  apply congrArg A.char
  apply determined bound rank sm sym r pivot add nt
  intro j a
  obtain ⟨h,hh⟩ := rows j a
  rw [← A.formula M _ (row_symmetric r j a),← A.formula N _ (row_symmetric r j a),← hh]
  exact DFunLike.congr_fun same h

theorem partial_eq_full (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1) (low : Low ρ A)
    {N : Mat P} (sym : N.IsSymm) (rank : N.rank ≤ 1) (r : Fin 3) (pivot : N r r ≠ 0)
    (i : H →* G) (rows : ∀ j a, ∃ h, i h = A.shear (row r j a)) :
    relations (ρ.comp i) ((A.char N).comp i) = relations ρ (A.char N) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,x⟩,rfl⟩
    exact Submodule.subset_span ⟨(i h,x),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,x⟩,rfl⟩
    let W := relations (ρ.comp i) ((A.char N).comp i)
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change W.mkQ (ρ g x - (A.char N g : k) • x) = 0
    rw [map_sub,map_smul,sub_eq_zero]
    apply scalar_on_quotient ρ comm per
    intro χ extn occ
    rw [unique_extension ρ A add nt low sym rank r pivot i rows extn occ]

theorem axis (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ y, ψ y ≠ 1) (low : Low ρ A)
    (r : Fin 3) {c : P} (nc : c ≠ 0)
    (i : H →* G) (rows : ∀ j a, ∃ h, i h = A.shear (row r j a))
    (B : Mat P) (sym : B.IsSymm) (off : B r r = 0) (x : V) :
    let W := relations (ρ.comp i) ((A.char (single r r c)).comp i)
    W.mkQ (ρ (A.shear B) x) = W.mkQ x := by
  classical
  let N : Mat P := single r r c
  have ns : N.IsSymm := transpose_single _ _ _
  have np : N r r ≠ 0 := by simpa [N] using nc
  have nr : N.rank ≤ 1 := by
    have e : N = vecMulVec (Pi.single r c) (Pi.single r (1 : P)) := by
      ext a b
      simp only [N,single_apply,vecMulVec_apply,Pi.single_apply]
      split_ifs <;> grind
    rw [e]
    exact rank_vecMulVec_le _ _
  have zero : ψ 0 = 1 := by
    have h := add 0 0
    rw [zero_add] at h
    exact (mul_left_cancel ((mul_one (ψ 0)).trans h)).symm
  have eq : A.char N (A.shear B) = 1 := by
    rw [A.formula N B sym,show N = single r r c from rfl,trace_single_mul,off,smul_zero,zero]
  have h := scalar_on_quotient ρ comm per i ((A.char N).comp i) x (A.shear B) 1
    (fun _ same freq => by
      rw [unique_extension ρ A add nt low ns nr r np i rows same freq,eq])
  rw [Units.val_one,one_smul] at h
  exact h

end ACSP.Shear
