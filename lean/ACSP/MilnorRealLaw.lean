import ACSP.MilnorRealRectangle

/-! # Real specialization of a rational K₂ multiplication law -/
namespace ACSP.Milnor
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace QuadraticForms
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R : Type} [Group R]

variable {G : Type} [Group G] [TopologicalSpace G] (A : Law F R)

/-- Compatibility in arbitrary sections. At one pair the real
multiplication law is given by symbols of local continuous units. -/
structure RealLaw (σ : F →+* ℝ) (i : R →* G) where
  law : Law ℝ G
  chart : ∃ g h : G, (fun p : G × G => law.c p.1 p.2) ∈ symbolsAt (g,h)
  compatible : ∃ b : R → KTwo ℝ, ∀ x y, law.c (i x) (i y) =
    change σ (A.c x y) - b x - b y + b (x*y)

variable [IsTopologicalGroup G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]

omit [NumberField F] in
theorem RealLaw.split {σ : F →+* ℝ} {i : R →* G} (D : RealLaw A σ i) :
    ∃ t : R → ZMod 2, ∀ x y, realBit σ (A.c x y) = t x + t y - t (x*y) := by
  obtain ⟨g,h,reg⟩ := D.chart
  obtain ⟨f,_,hf⟩ := D.law.split_real reg
  obtain ⟨b,hb⟩ := D.compatible
  refine ⟨fun x => f (i x) + realBit (RingHom.id ℝ) (b x),fun x y => ?_⟩
  have e := hf (i x) (i y)
  rw [hb,map_add,map_sub,map_sub,realBit_change,← map_mul] at e
  rw [← eq_sub_iff_add_eq,sub_eq_iff_eq_add,sub_eq_iff_eq_add] at e
  rw [e]
  ring

end
end ACSP.Milnor
