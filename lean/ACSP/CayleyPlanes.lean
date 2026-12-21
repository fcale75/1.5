import ACSP.CayleyRoots
import ACSP.Varying

/-!
# Restriction to varying quaternionic planes in type F₄

The index set runs over the allowed quaternion subalgebras. At v the
rotation is common to all the subgroups. The extra open condition on
the rational point can therefore concern just the ramification prime.
-/
namespace ACSP.Cayley
open Filter Topology Detection
open scoped commutatorElement
noncomputable section

variable {K E J G : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup J] [NormedSpace K J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ C A : Type} [Group Γ] [Group C] [Group A] [TopologicalSpace A]
    {I : Type} {F B L R : I → Type}
    [∀ i, Group (F i)] [∀ i, Group (B i)] [∀ i, Group (L i)]
    [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    {j : Γ →* C} {p : C →* A} {q : ∀ i, F i →* B i}
    {φ : ∀ i, F i →* C} {η : ∀ i, B i →* A}
    {l : ∀ i, Factor (L i) (B i)} {v : Factor G A} {s t : C}
    {D : Action K E J G}

structure Planes (D : Action K E J G) (j : Γ →* C) (p : C →* A)
    (q : ∀ i, F i →* B i) (φ : ∀ i, F i →* C) (η : ∀ i, B i →* A)
    (l : ∀ i, Factor (L i) (B i)) (v : Factor G A) (s : C) (target : A) (R : I → Type)
    [∀ i, Ring (R i)] [∀ i, Algebra K (R i)] where
  X : J
  sq : D.jordan.mul X X = D.jordan.one
  inv : s * s = 1
  base : D.reflect X = D.operator (v.proj (p s))
  proj : Continuous v.proj
  incl : Continuous v.incl
  Q : ∀ i, D.mat.Unitary (R i) (L i)
  localMap : ∀ i, L i →* G
  factor : ∀ i y, η i ((l i).incl y) = v.incl (localMap i y)
  axis : ∀ i, L i
  image : ∀ i, (Q i).image (axis i) = D.incl X
  fixed : ∀ i, localMap i (axis i) = v.proj (p s)
  conjugate : ∀ i b, (Q i).image (b * axis i * b⁻¹) = D.incl (D.act (localMap i b) X)
  torus : ∀ i, ∃ y, η i ((l i).incl y) = target
  points : ∃ O : Set A, IsOpen O ∧ (1 : A) ∈ closure O ∧
    ∀ γ, p (j γ) ∈ O → ∃ i, ∃ a : F i, φ i a = ⁅j γ,s⁆ ∧
      (Q i).image ((l i).proj (q i a) * axis i) = D.incl (D.act (v.proj (p (j γ))) X)

variable [CharZero K] [CompleteSpace K] [CompleteSpace E] [FiniteDimensional K E]

theorem Planes.geometry (Y : Planes D j p q φ η l v s (p t) R) {U : Subgroup A}
    (small : (U : Set A) ∈ 𝓝 1) : FamilyGeometry j p q φ η l s t U (fun _ => True) := by
  intro V hV m hm
  have h : v.proj (p s) * v.proj (p s) = 1 := by
    rw [← map_mul,← map_mul,Y.inv,map_one,map_one]
  have close : v.incl ⁻¹' (U : Set A) ∈ 𝓝 1 := Y.incl.continuousAt.preimage_mem_nhds
    (by rw [map_one]; exact small)
  have root := Action.uniform_pair hm Y.sq h Y.base close
  have ct : Tendsto v.proj (𝓝 1) (𝓝 1) := by simpa only [map_one] using Y.proj.tendsto 1
  obtain ⟨O,op,acc,points⟩ := Y.points
  obtain ⟨Z,sub,oz,hz⟩ := mem_nhds_iff.mp (ct.eventually root)
  refine ⟨O ∩ Z,op.inter oz,?_,?_⟩
  · rw [mem_closure_iff_nhds] at acc ⊢
    intro W hw
    obtain ⟨b,⟨bw,bz⟩,bo⟩ := acc (W ∩ Z) (inter_mem hw (oz.mem_nhds hz))
    exact ⟨b,bw,bo,bz⟩
  rintro γ ⟨go,gz⟩
  obtain ⟨i,a,e,act⟩ := points γ go
  obtain ⟨y,hy⟩ := Y.torus i
  obtain ⟨r,pr,hr⟩ := (show _ from sub gz) (Y.Q i) (Y.localMap i) (Y.axis i)
    ((l i).proj (q i a)) (Y.image i) act (Y.fixed i) (Y.conjugate i)
  exact ⟨i,trivial,a,e,⟨y,hy.symm ▸ mem_of_mem_nhds hV⟩,r,pr,by rw [Y.factor]; exact hr⟩

end
end ACSP.Cayley
