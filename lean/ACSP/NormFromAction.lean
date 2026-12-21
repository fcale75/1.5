import ACSP.DecompositionUnder

/-! # Reading splitting and ramification on the absolute Galois group -/
namespace ACSP.LocalIndex
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Arithmetic.FiniteIsometries
open LocalInertia FiniteIdeles SquareClasses
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {E A : Type} [Field E] [NumberField E] [Field A] [Algebra E A] [Normal E A]
    (q : HeightOneSpectrum (𝓞 E))
local notation "M" => q.adicCompletion E
local notation "T" => AlgebraicClosure (q.adicCompletion E)
local notation "Γ" => Gal(AlgebraicClosure (q.adicCompletion E)/q.adicCompletion E)

theorem action_above (j : A →+* T)
    (base : ∀ x, j (algebraMap E A x) = algebraMap M T (algebraMap E M x)) :
    ∃ ρ : Γ →* Gal(A/E), ∀ g x, j (ρ g x) = g (j x) := by
  let _ : Algebra A T := j.toAlgebra
  have : IsScalarTower E A T :=
    IsScalarTower.of_algebraMap_eq (R := E) (S := A) (A := T) fun x => (base x).symm
  refine ⟨(AlgEquiv.restrictNormalHom A).comp (AlgEquiv.restrictScalarsHom E),fun g x => ?_⟩
  exact (g.restrictScalars E).restrictNormal_commutes A x

omit [Normal E A] in
theorem norms_above (L : IntermediateField E A) [NumberField L] [IsGalois E L]
    [IsCyclic (L ≃ₐ[E] L)] (j : A →+* T)
    (base : ∀ x, j (algebraMap E A x) = algebraMap M T (algebraMap E M x))
    (ρ : Γ →* Gal(A/E)) (act : ∀ g x, j (ρ g x) = g (j x)) :
    ∃ N : Subgroup (M)ˣ, IsOpen (N : Set (M)ˣ) ∧ N.index = placeDegree L q ∧
      ((∀ g, ρ g ∈ L.fixingSubgroup) → placeDegree L q = 1) ∧
      ((∀ g ∈ inertia M, ρ g ∈ L.fixingSubgroup) → localUnits q ≤ N) ∧
      ∀ a : Lˣ, component q ((data E).δ (Units.map (Algebra.norm E) a)) ∈ N := by
  let σ := (AlgEquiv.restrictNormalHom L).comp ρ
  have equiv (g : Γ) (x : L) : j (σ g x) = g (j x) :=
    (congrArg j ((ρ g).restrictNormal_commutes L x)).trans (act g x)
  have kill (g : Γ) (h : ρ g ∈ L.fixingSubgroup) : σ g = 1 := by
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext (((ρ g).restrictNormal_commutes L x).trans
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp h x x.property))
  obtain ⟨N,op,idx,sp,un,compat⟩ := norm_at q (j.comp L.val.toRingHom) base σ equiv
  exact ⟨N,op,idx,fun h => sp (fun g => kill g (h g)),
    fun h => un (fun g hg => kill g (h g hg)),compat⟩

end
end ACSP.LocalIndex
