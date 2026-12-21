import ACSP.MilnorLocalCover

/-! # Accounting for a change of lifts of rational points -/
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

open Kernel.Relations

theorem lift_value (π : E →* R) (s : R → E) (hs : ∀ x, π (s x) = x) (w : FreeGroup R) :
    π (FreeGroup.lift s w) = value R w := by
  have eq : π.comp (FreeGroup.lift s) = value R := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hs,value_on]
  exact DFunLike.congr_fun eq w

theorem lifted_word {G : Type} [Group G] [TopologicalSpace G]
    (π : E →* R) (s : R → E) (hs : ∀ x, π (s x) = x)
    (b : measurableCocycles G) (ρ : R →* G) (t : E → Kernel.Circle)
    (h : ∀ x y, t x + t y - t (x*y) = b.val (ρ (π x),ρ (π y)))
    (w : Kernel.Relations.relations R) :
    wordSign b ρ w.val.val = t (FreeGroup.lift s w.val.val) := by
  let d := fun u => wordSign b ρ u - t (FreeGroup.lift s u)
  have add (x y) : d (x*y) = d x + d y := by
    unfold d
    rw [wordSign_mul,map_mul,← lift_value π s hs,← lift_value π s hs y,← h]
    abel
  let χ := MonoidHom.mk' (fun u => Multiplicative.ofAdd (d u))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  have zero : χ w.val.val = 1 := Abelianization.commutator_subset_ker χ w.val.property
  exact sub_eq_zero.mp (show d w.val.val = 0 from congrArg Multiplicative.toAdd zero)

/-- The rational extension, recorded only through the maps used in descent. -/
structure RationalCover (F : Type) [Field F] (π : E →* R) where
  surj : Function.Surjective π
  i : Multiplicative (KTwo F) →* E
  exact : i.range = π.ker

variable {π : E →* R} (Q : RationalCover F π)

/-- A splitting at a real embedding gives a character on the rational
extension which evaluates its kernel by the real Hilbert symbol. -/
def RationalCover.realSplit : Prop :=
  ∀ σ : F →+* ℝ, ∃ χ : E →* Multiplicative Kernel.Circle,
    ∀ z : KTwo F, (χ (Q.i (Multiplicative.ofAdd z))).toAdd = realSign σ z

variable (P : LocalFamily M) (ρ : R →* M.H)

/-- A map of extensions over the embedding F → Fᵥ, in the coordinates
of the local section. The central coordinate is additive. -/
def RationalCover.compatible : Prop :=
  ∀ v : Pl, ∃ t : E → KTwo (Kᵥ v),
    (∀ x y, t x + t y - t (x*y) =
      P.c v ((M.factor v).proj (ρ (π x)),(M.factor v).proj (ρ (π y)))) ∧
    ∀ z : KTwo F, t (Q.i (Multiplicative.ofAdd z)) = change (algebraMap F (Kᵥ v)) z

end
end ACSP.Milnor
