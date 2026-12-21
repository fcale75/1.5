import ACSP.SmallCircle
import ACSP.ArithmeticFunctor

/-!
# The congruence subgroup property after inverting one place

H denotes the local direct factor, U a compact open level. Allowing
H at that place changes the lattice to the preimage of HU. The
condition below is the usual finite-index subgroup formulation.
-/
namespace ACSP.Arithmetic
open Topology Set
noncomputable section
variable {R G E : Type} [Group R] [Group G] [Group E]

def InvertedCSP [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (H : Subgroup G) (U : OpenSubgroup G) : Prop :=
  ∀ K : Subgroup ((U.toSubgroup ⊔ H).comap ρ), K.FiniteIndex →
    ∃ W : OpenSubgroup G, ∀ x : (U.toSubgroup ⊔ H).comap ρ,
      ρ x.val ∈ W.toSubgroup ⊔ H → x ∈ K

variable [TopologicalSpace E] [IsTopologicalGroup E]

theorem finite_image_index (j : R →* E) (A : Subgroup E) (op : IsOpen (A : Set E))
    (L : Set E) (cp : IsCompact L) (cover : ∀ r, ∃ x ∈ L, ∃ a ∈ A, j r = x*a) :
    (A.comap j).FiniteIndex := by
  have := QuotientGroup.discreteTopology op
  let f := fun z : R ⧸ A.comap j => (QuotientGroup.mk (s := A) (j z.out))
  have inj : Function.Injective f := by
    intro y z h
    rw [← QuotientGroup.out_eq' y,← QuotientGroup.out_eq' z,QuotientGroup.eq,
      Subgroup.mem_comap,map_mul,map_inv]
    exact QuotientGroup.eq.mp h
  rw [Subgroup.finiteIndex_iff_finite_quotient,← Set.finite_range_iff inj]
  refine (cp.image (QuotientGroup.continuous_mk (N := A))).finite_of_discrete.subset ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨x,hx,a,ha,e⟩ := cover z.out
  exact ⟨x,hx,by unfold f; rw [e,QuotientGroup.mk_mul_of_mem _ ha]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] (ρ : R →* G)
    (p : E →* G) (j : R →* E) (eq : ∀ r, p (j r) = ρ r)
    (U : OpenSubgroup G) (H : Subgroup G) [H.Normal]

omit [IsTopologicalGroup G] in
include eq in
theorem inverted_index (cp : IsCompact (p ⁻¹' (U : Set G)))
    (A : Subgroup E) (op : IsOpen (A : Set E)) (full : H ≤ A.map p) :
    (A.comap (j.comp ((U.toSubgroup ⊔ H).comap ρ).subtype)).FiniteIndex := by
  apply finite_image_index _ _ op _ cp
  intro r
  obtain ⟨g,hg,h,hh,e⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show ρ r.val ∈ U.toSubgroup ⊔ H from r.property)
  obtain ⟨a,ha,rfl⟩ := full hh
  refine ⟨j r.val*a⁻¹,?_,a,ha,(inv_mul_cancel_right _ _).symm⟩
  change p (j r.val*a⁻¹) ∈ U
  rw [map_mul,map_inv,eq,← e,mul_inv_cancel_right]
  exact hg

include eq in
theorem inverted_contains (ct : Continuous p) (dense : DenseRange j)
    (cp : IsCompact (p ⁻¹' (U : Set G))) (csp : InvertedCSP ρ H U)
    (A : Subgroup E) (op : IsOpen (A : Set E)) (full : H ≤ A.map p) :
    p.ker ≤ A := by
  obtain ⟨W,h⟩ := csp _ (inverted_index ρ p j eq U H cp A op full)
  intro x hx
  by_contra n
  have o : IsOpen (p ⁻¹' ((U : Set G) ∩ (W : Set G)) ∩ (A : Set E)ᶜ) :=
    ((U.isOpen.inter W.isOpen).preimage ct).inter (A.isClosed_of_isOpen op).isOpen_compl
  obtain ⟨r,⟨u,w⟩,out⟩ := dense.exists_mem_open o ⟨x,by
    change p x ∈ (U : Set G) ∩ (W : Set G)
    rw [MonoidHom.mem_ker.mp hx]
    exact ⟨U.one_mem,W.one_mem⟩,n⟩
  have a : ρ r ∈ U.toSubgroup ⊔ H :=
    (le_sup_left : U.toSubgroup ≤ U.toSubgroup ⊔ H) (by rw [← eq]; exact u)
  have b : ρ r ∈ W.toSubgroup ⊔ H :=
    (le_sup_left : W.toSubgroup ≤ W.toSubgroup ⊔ H) (by rw [← eq]; exact w)
  exact out (h ⟨r,a⟩ b)

include eq in
theorem inverted_closure [TotallyDisconnectedSpace E] (ct : Continuous p) (dense : DenseRange j)
    (cp : IsCompact (p ⁻¹' (U : Set G))) (csp : InvertedCSP ρ H U)
    (D : Subgroup E) [D.Normal] (full : H ≤ D.map p) :
    (p.ker : Set E) ⊆ closure (D : Set E) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro W ow xw
  have o : IsOpen {k : E | k⁻¹*x ∈ W} := ow.preimage (continuous_id.inv.mul continuous_const)
  obtain ⟨K,op,small⟩ := Kernel.open_inside (U.toSubgroup.comap p) (U.isOpen.preimage ct)
    cp o (by simpa using xw)
  have sub : p.ker ≤ K ⊔ D := inverted_contains ρ p j eq U H ct dense cp csp (K ⊔ D)
    (Subgroup.isOpen_mono le_sup_left op) (full.trans (Subgroup.map_mono le_sup_right))
  obtain ⟨k,hk,d,hd,h⟩ := Subgroup.mem_sup_of_normal_right.mp (sub hx)
  refine ⟨d,?_,hd⟩
  have t : k⁻¹*x ∈ W := small hk
  rwa [← h,inv_mul_cancel_left] at t

open scoped commutatorElement in
omit [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G] [IsTopologicalGroup G]
    [H.Normal] in
theorem perfect_image [Group.IsPerfect H] (onto : Function.Surjective p) :
    H ≤ (⁅H.comap p,H.comap p⁆).map p := by
  have m : (H.comap p).map p = H := by
    rw [Subgroup.map_comap_eq,MonoidHom.range_eq_top.mpr onto,top_inf_eq]
  have h := congrArg (fun K : Subgroup H => K.map H.subtype)
    (Group.IsPerfect.commutator_eq_top (G := H))
  simp only [commutator_def,Subgroup.map_commutator,Subgroup.map_top,Subgroup.range_subtype] at h
  rw [Subgroup.map_commutator,m,h]

end
end ACSP.Arithmetic
