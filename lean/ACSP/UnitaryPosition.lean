import ACSP.OrthogonalFrame
import ACSP.Position

/-!
# The unitary family in Proposition 4.1

The remaining local hypothesis concerns all orthogonal bases near
the given one. It asks for the prescribed position, the map on rational
points and an auxiliary local conjugacy. It is independent of the
approximating element of the large group.
-/
namespace ACSP.Hermitian.Form
open Filter Topology Detection
open scoped commutatorElement

variable {F K D V : Type*} [Field F] [Field K] [DivisionRing D] [StarRing D]
    [CharZero D] [CharZero F] [Algebra F D] [Algebra F K] [AddCommGroup V] [Module D V]
    [TopologicalSpace D] [IsTopologicalRing D] [ContinuousInv₀ D] [T1Space D]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul D V]
    {H : Form D V} {e u z : V} {G A E L J : Type*} [Group G] [TopologicalSpace G] [Group E]
    [Group A] [TopologicalSpace A] [Group L]
    {R C M : J → Type*} [∀ a, Group (R a)] [∀ a, Group (C a)] [∀ a, Group (M a)]
    {j : H.group →* E} {p : E →* G} {π : G →* A}
    {φ : ∀ a, R a →* E} {η : ∀ a, C a →* G} {l : ∀ a, Factor (M a) (C a)}
    {i : L →* G} {position : J → Prop}

theorem family_position (ct : Continuous (fun p : V × V => H.h p.1 p.2))
    (B : QuaternionModel F D) (ι : K →+* D)
    (base : ∀ a : F, ι (algebraMap F K a) = algebraMap F D a)
    (smallF : ∀ W ∈ 𝓝 (0:D), ∃ r : F, r ≠ 0 ∧ algebraMap F D r ∈ W)
    (he : H.h e e ≠ 0) (eu : H.h e u = 0) (uu : H.h u u ≠ 0) (zz : H.h z z ≠ 0)
    (ze : H.h z e = 0) (uz : H.h u z = 0)
    (op : IsOpenMap π) (cp : Continuous π)
    (top : TopologicalSpace.induced H.matrix inferInstance =
      TopologicalSpace.induced (π.comp (p.comp j)) inferInstance)
    (locality : ∀ U ∈ 𝓝 (1:G), ∃ W ∈ 𝓝 (u,z), ∀ f : H.Frame e, (f.w,f.z) ∈ W →
      ∃ a, position a ∧ (∀ g ∈ H.special ι f.vectors, j g ∈ (φ a).range) ∧
        ∃ b ∈ U, ∃ h : L ≃* M a, ∀ x, η a ((l a).incl (h x)) = b * i x * b⁻¹) :
    FamilyPosition j p φ η l (j (point he)) i position := by
  intro U hU
  obtain ⟨W,hW,test⟩ := locality U hU
  obtain ⟨O,ho,acc,frames⟩ := unitary_frame ct B ι base smallF he eu uu zz ze uz _ _ op cp top hW
  refine ⟨O,ho,acc,?_⟩
  intro g hg
  obtain ⟨f,fw,mem⟩ := frames g hg
  obtain ⟨a,ha,inc,conj⟩ := test f fw
  obtain ⟨x,eq⟩ := inc _ mem
  exact ⟨a,ha,⟨x,eq.trans (map_commutatorElement j _ _)⟩,conj⟩

end ACSP.Hermitian.Form
