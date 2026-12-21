import ACSP.AdelicGroups

/-!
# Coordinates on a restricted product

At every place use a closed embedding into finitely many copies of
the local field. If outside a finite set, the chosen compact subgroup
is given by integral coordinates, this gives a closed embedding of
the restricted product into the corresponding copies of the adeles.
-/
namespace ACSP.LocalGroups
open Filter Topology RestrictedProduct
noncomputable section
variable {ι I X : Type} {R : ι → Type} [∀ v, TopologicalSpace (R v)]
    {O : ∀ v, Set (R v)} [TopologicalSpace X]

theorem continuous_restricted (f : X → RestrictedProduct R O cofinite)
    (ct : ∀ v, Continuous fun x => f x v)
    (near : ∀ x, ∃ S ∈ (cofinite : Filter ι), ∀ᶠ y in 𝓝 x, ∀ v ∈ S, f y v ∈ O v) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨S,hs,hy⟩ := near x
  let U := {y | ∀ v ∈ S, f y v ∈ O v}
  let g : U → RestrictedProduct R O (𝓟 S) := fun y =>
    RestrictedProduct.mk (fun v => f y.val v) (eventually_principal.mpr y.property)
  have cg : Continuous g := continuous_rng_of_principal_iff_forall.mpr fun v =>
    (ct v).comp continuous_subtype_val
  have onU : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_inclusion (le_principal_iff.mpr hs)).comp cg)
  exact onU.continuousAt hy

variable [Finite I] (L : LocalGroups ι) (p : ∀ v, L.G v → I → R v)
    (std : ∀ᶠ v in cofinite, ∀ g, g ∈ L.K v ↔ ∀ i, p v g i ∈ O v)
    (cl : ∀ v, IsClosedEmbedding (p v)) (op : ∀ v, IsOpen (O v))

def coordinates (std : ∀ᶠ v in cofinite, ∀ g, g ∈ L.K v ↔ ∀ i, p v g i ∈ O v) :
    L.H → I → RestrictedProduct R O cofinite :=
  fun g i => RestrictedProduct.mk (fun v => p v (g v) i) (by
    filter_upwards [std,g.eventually] with v h hv
    exact (h _).mp hv i)

include cl in
omit [Finite I] in
theorem coordinates_continuous : Continuous (L.coordinates p std) := by
  apply continuous_pi
  intro i
  exact mapAlong_continuous L.G R (A₁ := fun v => (L.K v : Set (L.G v))) (A₂ := O)
    (𝓕₁ := cofinite) (𝓕₂ := cofinite) id tendsto_id (fun v g => p v g i)
    (std.mono fun v h _ hg => (h _).mp hg i)
    (fun v => (continuous_apply i).comp (cl v).continuous)

include cl op in
theorem recover_continuous (f : X → L.H) (h : Continuous (L.coordinates p std ∘ f)) :
    Continuous f := by
  apply continuous_restricted
  · intro v
    apply (cl v).isInducing.continuous_iff.mpr
    exact continuous_pi fun i => (continuous_eval v).comp ((continuous_apply i).comp h)
  intro x
  let S := {v | f x v ∈ L.K v ∧ (∀ g, g ∈ L.K v ↔ ∀ i, p v g i ∈ O v)}
  refine ⟨S,inter_mem (f x).eventually std,?_⟩
  have ev : ∀ᶠ y in 𝓝 x, ∀ i, ∀ v ∈ S, p v (f y v) i ∈ O v := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_apply i).comp h).continuousAt.eventually
      ((isOpen_forall_imp_mem op (p := fun v => v ∈ S)).eventually_mem
        (fun v hv => (hv.2 _).mp hv.1 i))
  exact ev.mono fun y hy v hv => (hv.2 _).mpr fun i => hy i v hv

include cl op in
theorem coordinates_closed : IsClosedEmbedding (L.coordinates p std) := by
  let m := L.coordinates p std
  have inj : Function.Injective m := by
    intro x y eq
    apply RestrictedProduct.ext
    intro v
    exact (cl v).injective (funext fun i => congrArg (fun z => z i v) eq)
  let e := Equiv.ofInjective m inj
  have ct : Continuous (m ∘ e.symm) := continuous_subtype_val.congr fun x =>
    (congrArg Subtype.val (e.apply_symm_apply x)).symm
  let h : L.H ≃ₜ Set.range m := ⟨e,(L.coordinates_continuous p std cl).subtype_mk _,
    L.recover_continuous p std cl op e.symm ct⟩
  refine ⟨IsEmbedding.subtypeVal.comp h.isEmbedding,?_⟩
  let read := fun x : I → RestrictedProduct R O cofinite => fun v i => x i v
  have cr : Continuous read := continuous_pi fun v =>
    continuous_pi fun i => (continuous_eval v).comp (continuous_apply i)
  have eq : Set.range m = read ⁻¹' Set.range (Pi.map p) := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨fun v => g v,rfl⟩
    rintro ⟨a,ha⟩
    have all : ∀ᶠ v in cofinite, ∀ i, x i v ∈ O v :=
      eventually_all.mpr fun i => (x i).eventually
    have ok : ∀ᶠ v in cofinite, a v ∈ L.K v := by
      filter_upwards [std,all] with v hv hy
      apply (hv _).mpr
      rw [show p v (a v) = read x v from congrFun ha v]
      exact hy
    exact ⟨RestrictedProduct.mk a ok,funext fun i => by
      apply RestrictedProduct.ext
      intro v
      exact congrFun (congrFun ha v) i⟩
  exact eq.symm ▸ (IsClosedEmbedding.piMap cl).isClosed_range.preimage cr

end
end ACSP.LocalGroups
