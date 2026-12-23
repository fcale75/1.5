import ACSP.OddTowerMinors

/-! # Coinvariants by a row at a nonzero diagonal entry -/
namespace ACSP.Sp.PlaneTest
open Frequency Matrix

variable {I : Type*} [Fintype I] {P k G H V : Type*} [Field P] [NeZero (2 : P)] [Field k] [IsAlgClosed k]
    [Group G] [Group H] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (ρ : G →* V ≃ₗ[k] V)

/-- An abstract parametrization of the shear subgroup by symmetric
matrices. Only the values on symmetric arguments are used. -/
structure Pairing (I : Type*) [Fintype I] (G : Type*) [Group G] (ψ : P → kˣ) where
  shear : Matrix I I P → G
  char : Matrix I I P → G →* kˣ
  formula : ∀ M (B : Matrix I I P), B.IsSymm → char M (shear B) = ψ (trace (M * B))

variable (A : Pairing I G ψ)

def Low : Prop :=
  ∀ χ : G →* kˣ, ∀ x : V, Occurs ρ χ x →
    ∃ M : Matrix I I P, M.IsSymm ∧ M.rank ≤ 1 ∧ χ = A.char M

variable [DecidableEq I]
omit [IsAlgClosed k] in
theorem unique_extension (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ y, ψ y ≠ 1) (low : Low ρ A)
    {N : Matrix I I P} (sym : N.IsSymm) (rank : N.rank ≤ 1) (r : I) (pivot : N r r ≠ 0)
    (i : H →* G) (rows : ∀ j a, ∃ h, i h = A.shear (testRow r j a))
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
    {N : Matrix I I P} (sym : N.IsSymm) (rank : N.rank ≤ 1) (r : I) (pivot : N r r ≠ 0)
    (i : H →* G) (rows : ∀ j a, ∃ h, i h = A.shear (testRow r j a)) :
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

end ACSP.Sp.PlaneTest
