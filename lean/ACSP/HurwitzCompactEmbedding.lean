import ACSP.HurwitzFirstEmbedding

/-! # The first-level comparison via the compact open

On characters of the completed level it suffices to transport a
single cubic lift and any lifts of the symplectic residues.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace
variable {F : Type} [Field F] [Fintype F] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient F G}

open Levels Kernel CentralRestriction
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    {k : Type} [Field k] [CharP k 2]
    {L : LinearLift R C}

namespace CompactLevel
variable (A : CompactLevel L E)


variable [N.Normal]

theorem extend_cubic (a : E) (h : A.j a = (unit⁻¹,1))
    (f : LevelSpace.Space k N) :
    A.extend (operator (R.full k) f) = onV E A.U k a (A.extend f) := by
  obtain ⟨x,hx⟩ := L.joint_onto (unit⁻¹,1)
  have hc : cubic (L.q x) = unit⁻¹ := congrArg Prod.fst hx
  have hr : L.r x = 1 := congrArg Prod.snd hx
  rw [A.same_action a (A.d x) (h.trans (hx.symm.trans (A.extends_joint _).symm)),
    ← A.extend_full,hc,hr,map_one]
  rfl

variable {J W : Type} [Group J] [AddCommGroup W] [Module k W]
    (ρ : J →* W ≃ₗ[k] W) (B : Submodule k W)
    (r : Kernel.V A.U k →ₗ[k] W)

def embedding (inj : Function.Injective r) (fixed : ∀ y, r y ∈ B)
    (a : E) (ha : A.j a = (unit⁻¹,1))
    (T : W →ₗ[k] W) (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (away : ∀ y, T (r y) = r (onV E A.U k a y))
    (localLift : ∀ t, ∃ (b : E) (g : J), A.j b = (1,t) ∧
      ∀ y, ρ g (r y) = r (onV E A.U k b y)) : FirstEmbedding R ρ B where
  f := r.comp A.extend
  inj := inj.comp A.extend_injective
  first _ := fixed _
  T := T
  commute := comm
  cubic x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,away,A.extend_cubic a ha]
  lift g := by
    obtain ⟨t,rfl⟩ := C.onto g
    obtain ⟨b,u,e,m⟩ := localLift t
    refine ⟨u,fun x => ?_⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,m,A.extend_symplectic b t e]

end CompactLevel

end
end ACSP.Hurwitz.Arithmetic
