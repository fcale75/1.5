import ACSP.ArithmeticFunctor
import ACSP.Restriction

/-!
# Comparing the character quotient in two adelic realizations

The same rational group maps to both adelic groups. When the levels
cut out the same lattice, the induced map of arithmetic completions is
surjective. Injectivity on the adelic groups then gives surjectivity
on congruence kernels, so invariance of characters descends.
-/
namespace ACSP
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

namespace Detection
variable {E H G A k : Type} [Group E] [Group H] [Group G] [Group A] [Field k]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace H] [IsTopologicalGroup H]
    {p : E →* G} {q : H →* A} {f : H →* E} {η : A →* G}

theorem descend_invariants (ct : Continuous f) (sur : Function.Surjective f)
    (inj : Function.Injective η) (sq : ∀ x, p (f x) = η (q x))
    (vanish : ∀ x : X H q.ker k, x = 0) : ∀ x : X E p.ker k, x = 0 := by
  intro x
  obtain ⟨a,rfl⟩ := (invariants E p.ker k).mkQ_surjective x
  have fix : restrictV k ct sq a ∈ invariants H q.ker k :=
    (Submodule.Quotient.mk_eq_zero _).mp (vanish _)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro g
  obtain ⟨h,rfl⟩ := sur g
  have act := restriction_action ct sq h a
  rw [fix h] at act
  apply Subtype.ext
  funext z
  obtain ⟨y,e⟩ := sur z.val
  have hy : y ∈ q.ker := by
    apply inj
    rw [← sq,e,map_one,MonoidHom.mem_ker.mp z.property]
  have eq : z = (⟨f y,maps_kernel sq hy⟩ : p.ker) := Subtype.ext e.symm
  rw [eq]
  exact congrFun (congrArg Subtype.val act) ⟨y,hy⟩

end Detection

namespace Arithmetic
noncomputable section
variable {R G A : Type} [Group R] [Group G] [Group A] [TopologicalSpace G] [TopologicalSpace A]
    [IsTopologicalGroup G] [IsTopologicalGroup A] [TotallyDisconnectedSpace G]
    [TotallyDisconnectedSpace A] [T2Space G] [T2Space A]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (σ : R →* A) (W : OpenSubgroup A) (cw : IsCompact (W : Set A)) {η : G →* A}

include cp cw in
theorem change_target (ct : Continuous η) (eq : ∀ x, σ x = η (ρ x))
    (pre : ∀ g, g ∈ U ↔ η g ∈ W) :
    ∃ f : GroupOf ρ U →* GroupOf σ W, Continuous f ∧ Function.Surjective f ∧
      ∀ y, p σ W (f y) = η (p ρ U y) := by
  obtain ⟨f,c,h,sq⟩ := completion_map ρ U cp σ W cw (i := MonoidHom.id R)
    ct eq (fun g => (pre g).mp)
  have sub (x : lattice σ W) : j ρ U x.val ∈ level ρ U := by
    change ρ x.val ∈ U
    rw [pre,← eq]
    exact x.property
  obtain ⟨g,cg,hg⟩ := extend_lattice σ W cw (j ρ U) (level ρ U) (compact ρ U cp) sub
  have right : f ∘ g = id := by
    apply (rational_dense σ (cosetAction σ W)).equalizer (c.comp cg) continuous_id
    funext x
    change f (g (j σ W x)) = j σ W x
    rw [hg,h]
    rfl
  exact ⟨f,c,fun x => ⟨g x,congrFun right x⟩,sq⟩

def invariantCharacters (ρ : R →* G) (U : OpenSubgroup G) (k : Type) [Field k] : Prop :=
  ∀ x : X (GroupOf ρ U) (p ρ U).ker k, x = 0

include cp cw in
theorem change_target_vanish {k : Type} [Field k] (ct : Continuous η) (inj : Function.Injective η)
    (eq : ∀ x, σ x = η (ρ x)) (pre : ∀ g, g ∈ U ↔ η g ∈ W)
    (h : invariantCharacters ρ U k) : invariantCharacters σ W k := by
  obtain ⟨f,c,s,sq⟩ := change_target ρ U cp σ W cw ct eq pre
  exact Detection.descend_invariants c s inj sq h

end
end Arithmetic
end ACSP
