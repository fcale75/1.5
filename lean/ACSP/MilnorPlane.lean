import ACSP.MilnorDescent

/-! # A single algebraic torus calculation detects the pushed-out class -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R E : Type} [Group R] [Group E]

open Sp
local notation "Plane" v:max => GroupSp (Fin 1) (Kᵥ v)
variable (P : LocalFamily M) (sc : ∀ v, SecondCountableTopology (M.G v))

/-- Evaluate words in arbitrary lifts of the letters on a plane.
Either sign convention for the underlying K₂ symbol is allowed. -/
def LocalFamily.torus (v : Pl) (f : Plane v →* M.G v) : Prop :=
  ∃ t : FreeGroup (Plane v) → KTwo (Kᵥ v),
    (∀ x y, t x + t y - t (x*y) =
      P.c v (f (Relations.value (Plane v) x),f (Relations.value (Plane v) y))) ∧
    ∀ a b : (Kᵥ v)ˣ, let w := (RankOne.relation (0 : Fin 1) a b).val.val; t w = symbol a b ∨ t w = -symbol a b

theorem LocalFamily.plane_formula (v : Pl) (f : Plane v →* M.G v)
    (tor : P.torus v f) : (P.push sc).planeSymbol v f := by
  obtain ⟨t,ht,values⟩ := tor
  intro d _ a _
  let w := RankOne.relation (0 : Fin 1) (localization v d) (localization v a)
  let g := fun x => hilbert (Kᵥ v) (t x)
  have h (x y : FreeGroup (Plane v)) :
      g x + g y - g (x*y) = ((P.push sc).c v).val
        (f (Relations.value (Plane v) x),f (Relations.value (Plane v) y)) := by
    unfold g
    rw [← map_add,← map_sub,ht]
    rfl
  have lift := lifted_word (Relations.value (Plane v)) FreeGroup.of Relations.value_on
    ((P.push sc).c v) f g h w
  have id : (FreeGroup.lift FreeGroup.of : FreeGroup (Plane v) →* FreeGroup (Plane v)) =
      MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro x
    exact FreeGroup.lift_apply_of
  rw [id,MonoidHom.id_apply] at lift
  rw [lift]
  unfold g w
  have neg (z : KTwo (Kᵥ v)) : hilbert (Kᵥ v) (-z) = hilbert (Kᵥ v) z := by
    rw [map_neg]
    exact neg_eq_of_add_eq_zero_left (hilbert_two z)
  rcases values (localization v d) (localization v a) with e|e
  · rw [e,hilbert_symbol,angle_parity]
    rfl
  rw [e,neg,hilbert_symbol,angle_parity]
  rfl

end
end ACSP.Milnor
