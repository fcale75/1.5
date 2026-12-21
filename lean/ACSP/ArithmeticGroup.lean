import ACSP.CosetOrbits

/-!
# The arithmetic completion from a dense adelic homomorphism

The discrete set is the disjoint union of the rational coset spaces
for normal finite-index subgroups of the lattice. Its permutation
action records every finite quotient of that lattice.
-/
namespace ACSP.Arithmetic
open Equiv Topology Set
noncomputable section

variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] (ρ : R →* G)
    (U : OpenSubgroup G)

def Cosets := Σ N : FiniteIndexNormalSubgroup (lattice ρ U),
  R ⧸ N.toSubgroup.map (lattice ρ U).subtype

instance : TopologicalSpace (Cosets ρ U) := ⊥
instance : DiscreteTopology (Cosets ρ U) := ⟨rfl⟩

def tag (N : FiniteIndexNormalSubgroup (lattice ρ U))
    (y : R ⧸ N.toSubgroup.map (lattice ρ U).subtype) : Cosets ρ U := ⟨N,y⟩

theorem tag_injective (N : FiniteIndexNormalSubgroup (lattice ρ U)) :
    Function.Injective (tag ρ U N) := by
  intro a b h
  exact eq_of_heq (Sigma.mk.inj h).2

def cosetAction : R →* Perm (Cosets ρ U) where
  toFun r := Perm.sigmaCongrRight fun N =>
    MulAction.toPermHom R (R ⧸ N.toSubgroup.map (lattice ρ U).subtype) r
  map_one' := by
    apply Equiv.ext
    rintro ⟨N,y⟩
    change tag ρ U N ((1:R) • y) = tag ρ U N y
    rw [one_smul]
  map_mul' r s := by
    apply Equiv.ext
    rintro ⟨N,y⟩
    change tag ρ U N ((r*s) • y) = tag ρ U N (r • s • y)
    rw [mul_smul]

def base (N : FiniteIndexNormalSubgroup (lattice ρ U)) : Cosets ρ U :=
  ⟨N,QuotientGroup.mk (1:R)⟩

theorem coset_test (N : FiniteIndexNormalSubgroup (lattice ρ U)) (g : lattice ρ U) :
    cosetAction ρ U g.val (base ρ U N) = base ρ U N ↔ g ∈ N.toSubgroup := by
  change tag ρ U N (QuotientGroup.mk (g.val * (1:R))) =
    tag ρ U N (QuotientGroup.mk (1:R)) ↔ _
  rw [(tag_injective ρ U N).eq_iff,mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
  exact show g ∈ (N.toSubgroup.map (lattice ρ U).subtype).comap (lattice ρ U).subtype ↔ _ by
    rw [Subgroup.comap_map_eq_self_of_injective (lattice ρ U).subtype_injective]

variable [IsTopologicalGroup G]

theorem cosets_finite (cp : IsCompact (U : Set G)) (x : Cosets ρ U) :
    (orbit ρ (cosetAction ρ U) U x).Finite := by
  obtain ⟨N,y⟩ := x
  let t : (R ⧸ N.toSubgroup.map (lattice ρ U).subtype) → Cosets ρ U := tag ρ U N
  apply ((finite_orbit ρ U cp N.toSubgroup y).image t).subset
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨r • y,⟨⟨r,hr⟩,rfl⟩,rfl⟩

abbrev GroupOf := ClosedGroup ρ (cosetAction ρ U)
abbrev j : R →* GroupOf ρ U := rational ρ (cosetAction ρ U)
abbrev p : GroupOf ρ U →* G := projection ρ (cosetAction ρ U)

theorem compact (cp : IsCompact (U : Set G)) :
    IsCompact (p ρ U ⁻¹' (U : Set G)) :=
  compact_preimage _ _ _ cp (cosets_finite ρ U cp)

theorem properties [T2Space G] (cp : IsCompact (U : Set G)) (dense : DenseRange ρ) :
    Function.Surjective (p ρ U) ∧ IsOpenMap (p ρ U) ∧ IsProperMap (p ρ U) :=
  projection_properties (projection_continuous _ _)
    (DenseRange.of_comp (g := j ρ U) dense) U (compact ρ U cp)

end
end ACSP.Arithmetic
