import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Compact sets of finite adelic coordinates

It suffices to bound the rational elements that can move one compact
set to another when their finite components lie in one open subgroup.
A compact set of possible finite components meets only finitely many
cosets of that subgroup.
-/
namespace ACSP.Picard.Transport
open Set
variable {Γ D T : Type} [Group Γ] [TopologicalSpace D] [MulAction Γ D] [Group T]
    [TopologicalSpace T] [IsTopologicalGroup T] {δ : Γ →* T} {U : Subgroup T}

def meets (γ : Γ) (K L : Set D) : Prop := ∃ x ∈ K, γ • x ∈ L

def FiniteAt (δ : Γ →* T) (U : Subgroup T) (D : Type) [TopologicalSpace D]
    [MulAction Γ D] : Prop :=
  ∀ K L : Set D, IsCompact K → IsCompact L →
    {γ : Γ | δ γ ∈ U ∧ meets γ K L}.Finite

variable [ContinuousConstSMul Γ D] {K L : Set D}

omit [TopologicalSpace T] [IsTopologicalGroup T] in
theorem FiniteAt.fiber (h : FiniteAt δ U D) (k : IsCompact K) (l : IsCompact L)
    (z : T ⧸ U) : {γ : Γ | QuotientGroup.mk (δ γ) = z ∧ meets γ K L}.Finite := by
  by_cases ok : ∃ a, QuotientGroup.mk (δ a) = z
  · obtain ⟨a,rfl⟩ := ok
    have fin := h K ((a⁻¹ • ·) '' L) k (l.image (continuous_const_smul _))
    apply (fin.image (a * ·)).subset
    rintro γ ⟨eq,x,hx,hy⟩
    refine ⟨a⁻¹ * γ,⟨?_,x,hx,γ • x,hy,(mul_smul _ _ _).symm⟩,mul_inv_cancel_left _ _⟩
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp eq.symm
  exact Set.finite_empty.subset fun γ hγ => (ok ⟨γ,hγ.1⟩).elim

theorem FiniteAt.compact (h : FiniteAt δ U D) (op : IsOpen (U : Set T))
    (k : IsCompact K) (l : IsCompact L) {S : Set T} (s : IsCompact S) :
    {γ : Γ | δ γ ∈ S ∧ meets γ K L}.Finite := by
  let _ : DiscreteTopology (T ⧸ U) := QuotientGroup.discreteTopology op
  have fin := (s.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete
  apply (fin.biUnion (fun z _ => h.fiber k l z)).subset
  rintro γ ⟨hg,m⟩
  exact mem_biUnion ⟨_,hg,rfl⟩ ⟨rfl,m⟩

end ACSP.Picard.Transport
