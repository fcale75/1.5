import ACSP.CompactTransports

/-!
# Proper discontinuity with discrete component labels

Compact sets meet only finitely many copies of the symmetric space.
Fixing a source and a target label confines the finite components
of the rational group element to a compact set.
-/
namespace ACSP.Picard.Transport
open Set
variable {Γ D T : Type} [Group Γ] [TopologicalSpace D] [MulAction Γ D] [Group T]
    [TopologicalSpace T] [IsTopologicalGroup T] {δ : Γ →* T} {U : Subgroup T}

variable {X : Type} [TopologicalSpace X] [DiscreteTopology X] [MulAction Γ X]
    [ContinuousConstSMul Γ D]

theorem FiniteAt.proper (h : FiniteAt δ U D) (op : IsOpen (U : Set T))
    (bounded : ∀ x y : X, ∃ S : Set T, IsCompact S ∧ ∀ γ : Γ, γ • x = y → δ γ ∈ S) :
    ProperlyDiscontinuousSMul Γ (X × D) := by
  constructor
  intro K L k l
  let R (x y : X) := {γ : Γ | γ • x = y ∧ meets γ (Prod.snd '' K) (Prod.snd '' L)}
  have pair (x y : X) : (R x y).Finite := by
    obtain ⟨S,s,m⟩ := bounded x y
    apply (h.compact op (k.image continuous_snd) (l.image continuous_snd) s).subset
    exact fun γ hg => ⟨m γ hg.1,hg.2⟩
  have first := (k.image continuous_fst).finite_of_discrete
  have last := (l.image continuous_fst).finite_of_discrete
  apply (first.biUnion (fun x _ => last.biUnion (fun y _ => pair x y))).subset
  rintro γ ⟨z,⟨x,hx,rfl⟩,hy⟩
  exact mem_biUnion ⟨x,hx,rfl⟩ (mem_biUnion ⟨γ • x,hy,rfl⟩
    ⟨rfl,x.2,⟨x,hx,rfl⟩,γ • x,hy,rfl⟩)

theorem coset_bound (U : Subgroup T) (cp : IsCompact (U : Set T))
    (x y : T ⧸ U) : ∃ S : Set T, IsCompact S ∧ ∀ g : T, g • x = y → g ∈ S := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  let f (u : T) := b * u * a⁻¹
  refine ⟨f '' (U : Set T),cp.image (by unfold f; fun_prop),?_⟩
  intro g hg
  have eq : (QuotientGroup.mk (g*a) : T ⧸ U) = QuotientGroup.mk b := hg
  exact ⟨_,QuotientGroup.eq.mp eq.symm,by simp [f]⟩

end ACSP.Picard.Transport
