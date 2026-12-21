import ACSP.ArchimedeanFactors

/-! # Inflation from the finite adeles is an isomorphism on classes killed by two -/
namespace ACSP.Kernel
noncomputable section
open Topology Filter Set
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {R : Type} [Group R] [SecondCountableTopology G]
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [SimplyConnectedSpace L] [LocallyPathConnectedSpace L] [SecondCountableTopology L]
    [BaireSpace L] [BaireSpace (L × L)]
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L]
    (ρ : R →* G) (σ : R →* L)
local notation "i₁" => MonoidHom.inl G L
local notation "i₂" => MonoidHom.inr G L

def finitePull : borelCocycles ρ →+ borelCocycles (ρ.prod σ) where
  toFun b := ⟨fun z => b.val (z.1.1,z.2.1),b.property.1.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)),
    fun x => b.property.2.1 x.1,fun x => b.property.2.2.1 x.1,
    fun x y z => b.property.2.2.2.1 x.1 y.1 z.1,b.property.2.2.2.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def finiteInflation : BorelKernel ρ →+ BorelKernel (ρ.prod σ) :=
  QuotientAddGroup.map _ _ (finitePull ρ σ) (by
    rintro b ⟨u,mu,e⟩
    exact ⟨u ∘ Prod.fst,mu.comp measurable_fst,fun x y => e x.1 y.1⟩)

omit [TopologicalSpace G] [SecondCountableTopology G] [BorelSpace G] [IsTopologicalGroup G]
    [TopologicalSpace L] [IsTopologicalGroup L] [SimplyConnectedSpace L]
    [LocallyPathConnectedSpace L] [SecondCountableTopology L] [BaireSpace L]
    [BaireSpace (L × L)] [BorelSpace L] in
theorem finiteInflation_injective : Function.Injective (finiteInflation ρ σ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) z
  change (↑(finitePull ρ σ b) : BorelKernel (ρ.prod σ)) = 0 → (↑b : BorelKernel ρ) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  rintro ⟨u,mu,e⟩
  refine ⟨u ∘ i₁,mu.comp (measurable_id.prodMk measurable_const),fun x y => ?_⟩
  simp only [Function.comp_apply,map_mul]
  exact e (i₁ x) (i₁ y)

theorem finiteInflation_lift (z : BorelKernel (ρ.prod σ)) (two : z + z = 0) :
    ∃ w : BorelKernel ρ, finiteInflation ρ σ w = z := by
  obtain ⟨b,rfl,h⟩ := double_representative z two
  obtain ⟨t,mt,e⟩ := archimedean_separation b h
  obtain ⟨u,hu⟩ := b.property.2.2.2.2
  have mi : Measurable i₁ := measurable_id.prodMk measurable_const
  let a : borelCocycles ρ := ⟨fun p => b.val (i₁ p.1,i₁ p.2),
    b.property.1.comp ((mi.comp measurable_fst).prodMk (mi.comp measurable_snd)),
    fun x => by dsimp only; rw [map_one,b.property.2.1],
    fun x => by dsimp only; rw [map_one,b.property.2.2.1],
    fun x y z => by dsimp only; rw [map_mul,map_mul]; exact b.property.2.2.2.1 _ _ _,
    fun x => u x - t ((ρ.prod σ) x),by
      intro x y
      have d := (hu x y).trans (e _ _)
      dsimp only
      rw [map_mul]
      dsimp only [MonoidHom.prod_apply] at d ⊢
      rw [eq_sub_of_add_eq d.symm]
      abel⟩
  refine ⟨↑a,Eq.symm ?_⟩
  change (↑b : BorelKernel (ρ.prod σ)) = ↑(finitePull ρ σ a)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨t,mt,fun x y => sub_eq_iff_eq_add'.mpr (e x y)⟩

end
end ACSP.Kernel
