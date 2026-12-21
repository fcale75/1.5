import ACSP.DecompositionOrder
import ACSP.CyclicUnitIndex

/-! # Local norm groups from the action of the absolute Galois group -/
namespace ACSP.LocalIndex
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Arithmetic.FiniteIsometries
open LocalInertia TwoLines.PrimeGenerator SquareClasses IntermediateField MulAction
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalInertia.closureNorm LocalInertia.ultra primeAction
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L]
    (v : HeightOneSpectrum (𝓞 E))
local notation "K" => v.adicCompletion E
local notation "Ω" => AlgebraicClosure (v.adicCompletion E)
local notation "Γ" => Gal(AlgebraicClosure (v.adicCompletion E)/v.adicCompletion E)
variable (j : L →+* AlgebraicClosure (v.adicCompletion E))
    (base : ∀ x, j (algebraMap E L x) =
      algebraMap (v.adicCompletion E) (AlgebraicClosure (v.adicCompletion E)) (algebraMap E _ x))
open FiniteIdeles
variable [IsGalois E L] [IsCyclic (L ≃ₐ[E] L)]

include base in
theorem norm_at (ρ : Γ →* Gal(L/E)) (act : ∀ g x, j (ρ g x) = g (j x)) :
    ∃ N : Subgroup (K)ˣ, IsOpen (N : Set (K)ˣ) ∧ N.index = placeDegree L v ∧
      ((∀ g, ρ g = 1) → placeDegree L v = 1) ∧
      (LocalInertia.inertia K ≤ ρ.ker → localUnits v ≤ N) ∧
      ∀ a : Lˣ, component v ((data E).δ (Units.map (Algebra.norm E) a)) ∈ N := by
  have size := image_card v j base ρ act
  obtain ⟨M,fd,gal,cyc,deg,fix,compat⟩ := local_field (algebraMap E K) j base ρ act
  refine ⟨_,open_norm K M,(completion_index v M).trans (deg.trans size),?_,?_,compat⟩
  · intro h
    have bot : ρ.range = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨g,rfl⟩
      exact h g
    rw [← size,bot]
    simp
  intro hu
  exact completion_units v M fun x g hg => fix x g (hu hg)

end
end ACSP.LocalIndex
