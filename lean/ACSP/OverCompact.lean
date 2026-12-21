import ACSP.PrescribedLevel
import ACSP.Transfer

/-!
# Keeping a character over a compact part of the congruence quotient

The ambient completion need not be compact. Pull back only the
prescribed compact subgroup and apply normalized transfer there.
-/
namespace ACSP.Levels
open Kernel Filter Topology

variable {E A k : Type*} [Group E] [Group A] [Field k]
    {p : E →* A} {K : Subgroup A}

def over (p : E →* A) (K : Subgroup A) : K.comap p →* K :=
  (p.comp (K.comap p).subtype).codRestrict K (fun z => z.property)

theorem over_onto (onto : Function.Surjective p) (K : Subgroup A) :
    Function.Surjective (over p K) := by
  intro a
  obtain ⟨g,e⟩ := onto a.val
  exact ⟨⟨g,show p g ∈ K from e.symm ▸ a.property⟩,Subtype.ext e⟩

def below (p : E →* A) (K : Subgroup A) : (over p K).ker →* p.ker :=
  ((K.comap p).subtype.comp (over p K).ker.subtype).codRestrict p.ker
    (fun x => MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property)))

theorem below_onto (p : E →* A) (K : Subgroup A) : Function.Surjective (below p K) := by
  intro x
  have mem : x.val ∈ K.comap p := by
    change p x.val ∈ K
    rw [MonoidHom.mem_ker.mp x.property]
    exact K.one_mem
  exact ⟨⟨⟨x.val,mem⟩,MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp x.property))⟩,rfl⟩

variable [TopologicalSpace E] [TopologicalSpace A]

theorem over_open (op : IsOpenMap p) (K : Subgroup A) : IsOpenMap (over p K) := by
  intro U hU
  obtain ⟨S,hs,rfl⟩ := isOpen_induced_iff.mp hU
  have eq : over p K '' (Subtype.val ⁻¹' S) = Subtype.val ⁻¹' (p '' S) := by
    ext a
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨g.val,hg,rfl⟩
    · rintro ⟨g,hg,e⟩
      exact ⟨⟨g,show p g ∈ K from e.symm ▸ a.property⟩,hg,Subtype.ext e⟩
  rw [eq]
  exact (op _ hs).preimage continuous_subtype_val

omit [TopologicalSpace A] in
def on_below (K : Subgroup A) (f : V p.ker k) : V (over p K).ker k :=
  ⟨fun x => f.val (below p K x),fun x y => by simp only [map_mul,f.property.1],
    f.property.2.comp_continuous
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩

variable [IsTopologicalGroup E] [IsTopologicalGroup A] [TotallyDisconnectedSpace E]
    [TotallyDisconnectedSpace A] [CompactSpace K] {t : ℕ}

theorem over_invariant (proper : IsProperMap p) (onto : Function.Surjective p)
    (op : IsOpenMap p) (tk : (t:k) ≠ 0)
    (lim : ∀ a : K, Tendsto (fun n : ℕ => a^(t^n)) atTop (𝓝 1))
    (f : V p.ker k)
    (inv : ∀ g : E, p g ∈ K → ∀ x y : p.ker, y.val = g*x.val*g⁻¹ → f.val y = f.val x) :
    ∃ F : V (K.comap p) k, ∀ y : K.comap p, ∀ x : p.ker, y.val = x.val → F.val y = f.val x := by
  have : CompactSpace (K.comap p) :=
    isCompact_iff_compactSpace.mp (proper.isCompact_preimage
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)))
  have ct : Continuous (over p K) :=
    (proper.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨F,hF,_⟩ := extend_invariant ct (over_onto onto K) (over_open op K) tk lim
    (on_below K f) (fun g x y e => inv g.val g.property (below p K x) (below p K y)
      (congrArg Subtype.val e))
  refine ⟨F,fun y x eq => ?_⟩
  have mem : y ∈ (over p K).ker := MonoidHom.mem_ker.mpr
    (Subtype.ext (show p y.val = 1 by rw [eq,MonoidHom.mem_ker.mp x.property]))
  exact (hF ⟨y,mem⟩).trans (congrArg f.val (Subtype.ext eq))

end ACSP.Levels
