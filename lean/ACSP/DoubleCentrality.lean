import ACSP.CentralAfterInverting

/-!
# A central kernel after inverting a place suffices for local fixed vectors

Write P for the preimage of the local group. Suppose [E,C] lies in the
closure of [P,P]. If P fixes C/N then E fixes [E,C] modulo N. Hence for
each x in C the map a ↦ [a,x] modulo N is a homomorphism. It factors
through G, where density of the commutator subgroup forces it to vanish.
-/
namespace ACSP.Kernel
open Topology Detection
open scoped commutatorElement
attribute [local instance] conjugation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L]
    [TopologicalSpace G] [T2Space G] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* G) (v : Factor L G)

theorem fixed_on_commutators (ct : Continuous p) (onto : Function.Surjective p)
    (N : Subgroup p.ker) [N.Normal] (cl : IsClosed (N : Set p.ker))
    (fixed : ∀ a : E, p a ∈ v.incl.range → ∀ x : p.ker, (a • x)*x⁻¹ ∈ N)
    (a : E) (x : p.ker)
    (hx : x.val ∈ closure ((⁅v.incl.range.comap p,v.incl.range.comap p⁆ : Subgroup E) : Set E)) :
    (a • x)*x⁻¹ ∈ N := by
  let H := v.incl.range
  obtain ⟨h,e⟩ := onto (v.incl (v.proj (p a)))
  let b := h⁻¹*a
  have hb : v.proj (p b) = 1 := by
    unfold b
    rw [map_mul,map_inv,e,map_mul,map_inv,v.left,inv_mul_cancel]
  have away : ∀ g ∈ H, Commute (p b) g := by
    rintro _ ⟨y,rfl⟩
    exact (v.apart y _ hb).symm
  have l : (b • x)*x⁻¹ ∈ N := by
    have k : IsClosed (p.ker : Set E) := isClosed_singleton.preimage ct
    have n : IsClosed (N.map p.ker.subtype : Set E) :=
      k.isClosedEmbedding_subtypeVal.isClosedMap _ cl
    have c : Continuous (fun y : E => ⁅b,y⁆) :=
      ((continuous_const.mul continuous_id).mul continuous_const).mul continuous_id.inv
    have e : ⁅b,x.val⁆ ∈ N.map p.ker.subtype :=
      closure_minimal (fun _ h => commutator_trivial p H N fixed b away h)
        (n.preimage c) hx
    obtain ⟨z,hz,eq⟩ := e
    exact (show z = (b • x)*x⁻¹ from Subtype.ext eq) ▸ hz
  have r := fixed h ⟨_,e.symm⟩ (b • x)
  have u := N.mul_mem r l
  rw [mul_assoc,inv_mul_cancel_left,← mul_smul,show h*b = a from mul_inv_cancel_left _ _] at u
  exact u

theorem central_of_double (ct : Continuous p) (onto : Function.Surjective p)
    (op : IsOpenMap p) (perf : Dense (commutator G : Set G))
    (sub : ∀ a : E, ∀ x : p.ker, ⁅a,x.val⁆ ∈
      closure ((⁅v.incl.range.comap p,v.incl.range.comap p⁆ : Subgroup E) : Set E)) :
    Centrality p.ker p v.incl.range := by
  intro N norm cl _ fixed a x
  have := abelian_target p v.incl.range N fixed
  let d : E → p.ker := fun b => (b • x)*x⁻¹
  let q := QuotientGroup.mk' N
  have mul (b c : E) : q (d (b*c)) = q (d b) * q (d c) := by
    have fix := fixed_on_commutators p v ct onto N cl fixed b (d c) (sub c x)
    have eq : q (b • d c) = q (d c) :=
      QuotientGroup.eq_iff_div_mem.mpr (by rw [div_eq_mul_inv]; exact fix)
    have dd : d (b*c) = (b • d c) * d b := by
      simp only [d,mul_smul,smul_mul',smul_inv',mul_assoc,inv_mul_cancel_left]
    rw [dd,map_mul,eq]
    exact isMulCommutative_iff.mp this _ _
  let f : E →* (p.ker ⧸ N) := MonoidHom.mk' (fun b => q (d b)) mul
  have closed : IsClosed (f.ker : Set E) := by
    have e : (f.ker : Set E) = d ⁻¹' (N : Set p.ker) :=
      Set.ext fun b => QuotientGroup.eq_one_iff (d b)
    rw [e]
    apply cl.preimage
    apply Continuous.subtype_mk
    exact ((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const
  have csub : p.ker ≤ f.ker := by
    intro b hb
    exact (QuotientGroup.eq_one_iff (d b)).mpr
      (fixed b (by rw [MonoidHom.mem_ker.mp hb]; exact v.incl.range.one_mem) x)
  have h : commutator G ≤ f.ker.map p := by
    have m : (commutator E).map p = commutator G := by
      rw [commutator_def,Subgroup.map_commutator,Subgroup.map_top,
        MonoidHom.range_eq_top.mpr onto,commutator_def]
    rw [← m]
    exact Subgroup.map_mono (Abelianization.commutator_subset_ker f)
  apply (QuotientGroup.eq_one_iff (d a)).mp
  change a ∈ f.ker
  by_contra n
  obtain ⟨_,⟨b,hb,rfl⟩,hy⟩ := perf.inter_open_nonempty _
    (op _ closed.isOpen_compl) ⟨p a,a,n,rfl⟩
  have m : b ∈ (f.ker.map p).comap p := h hy
  rw [Subgroup.comap_map_eq,sup_eq_left.mpr csub] at m
  exact hb m

end
end ACSP.Kernel
