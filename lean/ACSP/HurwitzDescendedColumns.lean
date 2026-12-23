import ACSP.HurwitzExpandColumns

/-! # Descending both generator matrices from the large field -/
namespace ACSP.Hurwitz.FiniteModel
open Module Words Presentation groupCohomology
noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H)

open Machine BaseField
variable {L : Type} [Field L] [Algebra L k] [Module L V] [IsScalarTower L k V]
    {n : ℕ} (c : Basis (Fin n) k V)

open BinaryMinor

variable [Algebra F L] {r : ℕ} (u : Basis (Fin r) F L) (b : ℕ → V)

section
variable (gens : ∀ g : Gen, ∀ i, V.ρ (PresentedGroup.of g) (c i) ∈ formSpace V c L)
variable [Module F (descended V c gens)] [IsScalarTower F L (descended V c gens)]

theorem descended_formula (matchb : Matches V c u b) {w : Gen → ℕ → ℕ}
    (h : ColumnIdentity V b (n*r) w) (g : Bool) (i : Fin (n*r)) :
    (binary (descended V c gens)).ρ (if g then B else A) (expanded u (formBasis V c gens) i) =
      readBits (expanded u (formBasis V c gens)) (w g i.val) := by
  have inj : Function.Injective (intoSpace V c gens) := fun _ _ eq => Subtype.ext eq
  rw [show (if g then B else A) = (PresentedGroup.of g : H) by cases g <;> rfl]
  apply inj
  change V.ρ (PresentedGroup.of g) (intoSpace V c gens (expanded u (formBasis V c gens) i)) =
    intoSpace V c gens (readBits (expanded u (formBasis V c gens)) (w g i.val))
  rw [expanded_digits V c u b gens matchb,expanded_decode V c u b gens matchb,h g i.val i.isLt]

end

variable (matchb : Matches V c u b) (hr : 0 < r) (one : u ⟨0,hr⟩ = 1)
    {p : ℕ} (size : count p = n*r) (deg : Formula.degree p = r)

include matchb hr one size deg
omit [Module L V] [IsScalarTower L k V]

theorem first_from_columns (hn : 0 < n) (e : V →ₗ[k] k) (origin : c.coord ⟨0,hn⟩ = e)
    (h : ColumnIdentity V b (n*r) (Formula.column p)) : FirstTable V p e := by
  let _ : Module L V := Module.compHom V (algebraMap L k)
  have : IsScalarTower L k V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have gens := column_mem V c u b matchb hr one h
  let _ : Module F (descended V c gens) := Module.compHom _ (algebraMap F L)
  have : IsScalarTower F L (descended V c gens) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact FirstTable.basis u (formBasis V c gens) c hn size deg
    (descended_formula V c u b gens matchb h) (compatible_form V c gens) origin

theorem other_from_columns (square : Bool)
    (h : ColumnIdentity V b (n*r) (otherColumn p square)) : OtherTable V p square := by
  let _ : Module L V := Module.compHom V (algebraMap L k)
  have : IsScalarTower L k V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have gens := column_mem V c u b matchb hr one h
  let _ : Module F (descended V c gens) := Module.compHom _ (algebraMap F L)
  have : IsScalarTower F L (descended V c gens) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact OtherTable.basis u (formBasis V c gens) c size deg
    (descended_formula V c u b gens matchb h) (compatible_form V c gens)

end
end ACSP.Hurwitz.FiniteModel
