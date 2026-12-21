import ACSP.UniformRoots
import ACSP.Varying

/-!
# Reducing the two geometric hypotheses to position

For the coordinate subgroup we need a rational change of basis which
is small at the prescribed places and at the auxiliary place. For
the unitary family only the latter change of basis is needed here,
since the condition at the prescribed places is part of position.
-/
namespace ACSP.Detection
open Filter Topology
open scoped commutatorElement

variable {Γ E G F B L R : Type*} [Group Γ] [Group E] [Group G] [Group F] [Group B]
    [Group L] [Group R] [TopologicalSpace G] {p : E →* G} {j : Γ →* E}
    {q : F →* B} {φ : F →* E} {η : B →* G}
    {v : Factor R G} {l : Factor L B} {s t : E} {K : Subgroup G}

def CoordinatePosition (j : Γ →* E) (p : E →* G) (φ : F →* E) (v : Factor R G)
    (s : E) (D : OpenSubgroup G) : Prop :=
  ∀ U ∈ 𝓝 (1:G), ∃ O : Set G, IsOpen O ∧ (1:G) ∈ closure O ∧
    ∀ γ : Γ, p (j γ) ∈ O → ∃ (β : Γ) (a : F), p (j β) ∈ D ∧
      v.part (p (j β)) ∈ U ∧ transport (j β) φ a = ⁅j γ,s⁆

variable [IsTopologicalGroup G]

theorem CoordinatePosition.geometry [TopologicalSpace L] {D : OpenSubgroup G}
    (pos : CoordinatePosition j p φ v s D) (ct : Continuous v.part)
    (square : ∀ a, p (φ a) = η (q a)) (compat : ∀ b, η (l.incl (l.proj b)) = v.part (η b))
    (emb : IsEmbedding (η.comp l.incl)) (roots : LocalPower.AtOne L)
    (inside : p t ∈ (η.comp l.incl).range) (small : (K : Set G) ∈ 𝓝 1) :
    Geometry j p q φ η l s t D K := by
  intro U hu m hm
  obtain ⟨C,hC,V,hV,test⟩ := uniform_roots emb roots inside hu small hm
  obtain ⟨O,op,acc,span⟩ := pos C hC
  obtain ⟨O',op',acc',sub,near⟩ := trim_commutator v op acc (p s) ct hV
  refine ⟨O',op',acc',?_⟩
  intro γ hγ
  obtain ⟨β,a,hβ,hb,e⟩ := span γ (sub hγ)
  let b := p (j β)
  let i := η.comp l.incl
  have act (x : L) : transport b η (l.incl x) = v.part b * i x * (v.part b)⁻¹ := by
    apply v.transport_part
    rw [← compat,l.left]
  have z : transport b η (q a) = ⁅p (j γ),p s⁆ := by
    change b * η (q a) * b⁻¹ = _
    rw [← square]
    rw [← map_commutatorElement,← e]
    change b * p (φ a) * b⁻¹ = p (j β * φ a * (j β)⁻¹)
    rw [map_mul,map_mul,map_inv]
  obtain ⟨⟨h,nh⟩,root⟩ := test _ hb
  refine ⟨β,a,hβ,e,⟨h,by rw [act]; exact nh⟩,?_⟩
  have hv := near _ hγ
  rw [← z] at hv
  change v.part (b * η (q a) * b⁻¹) ∈ V at hv
  rw [map_mul,map_mul,map_inv,← compat] at hv
  obtain ⟨y,hy,ey⟩ := root (l.proj (q a)) hv
  exact ⟨y,hy,by rw [act]; exact ey⟩

variable {J H : Type*} [Group H] {F' B' L' : J → Type*}
    [∀ i, Group (F' i)] [∀ i, Group (B' i)] [∀ i, Group (L' i)]
    {q' : ∀ i, F' i →* B' i} {φ' : ∀ i, F' i →* E} {η' : ∀ i, B' i →* G}
    {l' : ∀ i, Factor (L' i) (B' i)} {i : H →* G} {position : J → Prop}

def FamilyPosition (j : Γ →* E) (p : E →* G) (φ' : ∀ i, F' i →* E)
    (η' : ∀ i, B' i →* G) (l' : ∀ i, Factor (L' i) (B' i)) (s : E)
    (i : H →* G) (position : J → Prop) : Prop :=
  ∀ U ∈ 𝓝 (1:G), ∃ O : Set G, IsOpen O ∧ (1:G) ∈ closure O ∧
    ∀ γ : Γ, p (j γ) ∈ O → ∃ a, position a ∧ (∃ z : F' a, φ' a z = ⁅j γ,s⁆) ∧
      ∃ b ∈ U, ∃ e : H ≃* L' a, ∀ x, η' a ((l' a).incl (e x)) = b * i x * b⁻¹

theorem FamilyPosition.geometry [TopologicalSpace H]
    (pos : FamilyPosition j p φ' η' l' s i position) (ct : Continuous v.part)
    (square : ∀ a z, p (φ' a z) = η' a (q' a z))
    (compat : ∀ a z, η' a ((l' a).incl ((l' a).proj z)) = v.part (η' a z))
    (emb : IsEmbedding i) (roots : LocalPower.AtOne H)
    (inside : p t ∈ i.range) (small : (K : Set G) ∈ 𝓝 1) :
    FamilyGeometry j p q' φ' η' l' s t K position := by
  intro U hu m hm
  obtain ⟨C,hC,V,hV,test⟩ := uniform_roots emb roots inside hu small hm
  obtain ⟨O,op,acc,span⟩ := pos C hC
  obtain ⟨O',op',acc',sub,near⟩ := trim_commutator v op acc (p s) ct hV
  refine ⟨O',op',acc',?_⟩
  intro γ hγ
  obtain ⟨a,ha,⟨z,ez⟩,b,hb,e,act⟩ := span γ (sub hγ)
  obtain ⟨⟨h,nh⟩,root⟩ := test _ hb
  refine ⟨a,ha,z,ez,⟨e h,by rw [act]; exact nh⟩,?_⟩
  let x := (l' a).proj (q' a z)
  have hv : b * i (e.symm x) * b⁻¹ ∈ V := by
    rw [← act,e.apply_symm_apply]
    unfold x
    rw [compat,← square,ez,map_commutatorElement]
    exact near _ hγ
  obtain ⟨y,hy,ey⟩ := root _ hv
  exact ⟨e y,by rw [← map_pow,hy,e.apply_symm_apply],by rw [act]; exact ey⟩

end ACSP.Detection
