import ACSP.HurwitzFiniteSpan

/-!
# The coordinates after scalar restriction

In the chosen bases the scalar-extension map is simply the
inclusion of the L-span. Each vector of the binary basis maps
to the corresponding multiple of a basis vector over k.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module Words Presentation groupCohomology
noncomputable section
variable {k : Type} [Field k] (V : Rep.{0} k H)

open Machine BaseField
variable {L : Type} [Field L] [Algebra L k] [Module L V] [IsScalarTower L k V]
    {n : ℕ} (c : Basis (Fin n) k V)

variable (gens : ∀ g : Gen, ∀ i, V.ρ (PresentedGroup.of g) (c i) ∈ formSpace V c L)

abbrev descended := Rep.of (onSpan V c gens)

def formBasis : Basis (Fin n) L (descended V c gens) := c.restrictScalars L

def intoSpace : descended V c gens →+ V :=
  (formSpace V c L).subtype.toAddMonoidHom

theorem form_vector (i : Fin n) :
    intoSpace V c gens (formBasis V c gens i) = c i :=
  Basis.restrictScalars_apply L c i

theorem into_scalar (a : L) (x : descended V c gens) :
    intoSpace V c gens (a • x) = algebraMap L k a • intoSpace V c gens x := by
  rw [IsScalarTower.algebraMap_smul]
  rfl

theorem embed_into (x : descended V c gens) :
    Extension.embed (formBasis V c gens) c x = intoSpace V c gens x := by
  rw [← (formBasis V c gens).sum_repr x]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Extension.scalar,Extension.basis_vector,into_scalar,form_vector]

theorem compatible_form : Extension.Compatible (formBasis V c gens) c := by
  intro g i
  rw [embed_into]
  change V.ρ (PresentedGroup.of g) (intoSpace V c gens (formBasis V c gens i)) = _
  rw [form_vector]

open BinaryMinor
variable [Algebra F L] [Module F (descended V c gens)]
    [IsScalarTower F L (descended V c gens)]
    {r : ℕ} (u : Basis (Fin r) F L)

theorem expanded_into (i : Fin r) (j : Fin n) :
    intoSpace V c gens (expanded u (formBasis V c gens) (pack (i,j))) =
      algebraMap L k (u i) • c j := by
  rw [expanded_apply,into_scalar,form_vector]


end
end ACSP.Hurwitz.FiniteModel
