import ACSP.CentralChange

/-! # The arithmetic topology at an arbitrary compact open subgroup

In the completion the inverse image of the compact open subgroup is
profinite. Its topology on the rational lattice sees every finite index
subgroup, including those that do not come from congruence conditions. -/
namespace ACSP.Arithmetic
open Topology Filter
noncomputable section
variable {R G E : Type} [Group R] [Group G] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E]

def ArithmeticBasis (Γ : Subgroup R) (i : R →* E) : Prop :=
  (comap i (𝓝 1)).HasBasis (fun K : Subgroup Γ => K.FiniteIndex)
    (fun K => Subtype.val '' (K : Set Γ))

variable [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] (ρ : R →* G) (U : OpenSubgroup G)

theorem arithmetic_basis (cp : IsCompact (U : Set G)) :
    ArithmeticBasis (lattice ρ U) (j ρ U) := by
  constructor
  intro S
  constructor
  · intro h
    obtain ⟨T,ht,le⟩ := mem_comap.mp h
    obtain ⟨V,sub,op,one⟩ := mem_nhds_iff.mp ht
    obtain ⟨A,oa,inc⟩ := Kernel.open_inside (level ρ U) (level_open ρ U)
      (compact ρ U cp) op one
    let f := (j ρ U).comp (lattice ρ U).subtype
    have fin : (A.comap f).FiniteIndex := finite_image_index f A oa _ (compact ρ U cp)
      (fun x => ⟨f x,x.property,1,A.one_mem,(mul_one _).symm⟩)
    refine ⟨A.comap f,fin,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact le (sub (inc hx))
  rintro ⟨K,fin,le⟩
  let N : FiniteIndexNormalSubgroup (lattice ρ U) := { toSubgroup := K.normalCore }
  obtain ⟨V,op,one,sub⟩ := lattice_detects ρ U N
  refine mem_comap.mpr ⟨Subtype.val '' V,
    ((level_open ρ U).isOpenMap_subtype_val V op).mem_nhds ⟨1,one,rfl⟩,?_⟩
  rintro r ⟨x,hx,eq⟩
  have hr : r ∈ lattice ρ U := show j ρ U r ∈ level ρ U from eq ▸ x.property
  let y : lattice ρ U := ⟨r,hr⟩
  have e : x = atLattice ρ U y := Subtype.ext eq
  exact le ⟨y,K.normalCore_le (sub y (e ▸ hx)),rfl⟩

omit [TotallyDisconnectedSpace G] in
theorem arithmetic_locally_compact (cp : IsCompact (U : Set G)) :
    LocallyCompactSpace (GroupOf ρ U) :=
  (compact ρ U cp).locallyCompactSpace_of_mem_nhds_of_group
    ((level_open ρ U).mem_nhds (level ρ U).one_mem)

end
end ACSP.Arithmetic
