import ACSP.FrameLevel
import ACSP.SeparateFactor

/-!
# Omitting all places above t

The closure of the rational points with the t-components removed
is defined in the ambient group. It does not use any bases for the
special linear groups. The kernel of projection at t embeds into it.
-/
namespace ACSP.Detection.FactorFamily
open Topology Arithmetic
noncomputable section
variable {I L G R H : Type} [Fintype I] [Group L] [Group G] [Group R] [Group H]
    (D : FactorFamily I L G)

def bundle : Factor (I → L) G where
  incl := D.product
  proj := MonoidHom.pi (fun i => (D.place i).proj)
  left x := funext (D.projection x)
  apart x y h := by
    apply Commute.list_prod_left
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact (D.place i).apart _ _ (congrFun h i)

variable [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : R →* G) (S : Subgroup R) (w : Factor H (adelic ρ S))

local notation "A" => adelic ρ S
local notation "B" => adelic (D.bundle.outside.comp ρ) S

theorem drop_places (inside : ∀ h, (w.incl h).val ∈ D.product.range)
    (same : ∀ y i, (D.place i).proj (w.incl (w.proj y)).val = (D.place i).proj y.val)
    (y : A) :
    (w.remainder y).val.val = D.bundle.outside y.val := by
  obtain ⟨x,hx⟩ := inside (w.proj y)
  have e : D.bundle.proj y.val = x := by
    funext i
    change (D.place i).proj y.val = x i
    rw [← same,← hx,D.projection]
  change y.val * (w.incl (w.proj y)).val⁻¹ = y.val * (D.product (D.bundle.proj y.val))⁻¹
  rw [e,hx]

variable [TopologicalSpace H] [T2Space H] (inc : Continuous w.incl) (pr : Continuous w.proj)

include inc pr in
theorem outside_embedding (inside : ∀ h, (w.incl h).val ∈ D.product.range)
    (same : ∀ y i, (D.place i).proj (w.incl (w.proj y)).val = (D.place i).proj y.val) :
    ∃ e : w.proj.ker →* B, IsClosedEmbedding e ∧
      ∀ y, e (w.remainder (Arithmetic.diagonal ρ S y)) = Arithmetic.diagonal (D.bundle.outside.comp ρ) S y := by
  let i := (A).subtype.comp w.proj.ker.subtype
  have ct : Continuous (fun y : A => (w.remainder y).val.val) :=
    continuous_subtype_val.comp (continuous_id.mul (inc.comp pr).inv)
  have mem (a : w.proj.ker) : i a ∈ B := by
    have all : ∀ x : A, (w.remainder x).val.val ∈ B := by
      intro x
      have closed : IsClosed (B : Set G) := Subgroup.isClosed_topologicalClosure _
      refine closure_minimal ?_ (closed.preimage ct) (diagonal_dense ρ S x)
      rintro _ ⟨y,rfl⟩
      change (w.remainder (Arithmetic.diagonal ρ S y)).val.val ∈ B
      rw [D.drop_places ρ S w inside same]
      exact (Arithmetic.diagonal (D.bundle.outside.comp ρ) S y).property
    have eq : (w.remainder a.val).val = a.val := w.outside_eq a.property
    have m := all a.val
    rw [eq] at m
    exact m
  let e := i.codRestrict (B) mem
  refine ⟨e,?_,fun y => Subtype.ext (D.drop_places ρ S w inside same _)⟩
  have closed : IsClosed (w.proj.ker : Set (A)) := isClosed_eq pr continuous_const
  apply IsClosedEmbedding.of_comp (f := e) (g := (B).subtype) IsEmbedding.subtypeVal
  have hi : IsClosedEmbedding (A).subtype :=
    IsClosedEmbedding.subtypeVal (p := fun x => x ∈ A) (Subgroup.isClosed_topologicalClosure _)
  have hj : IsClosedEmbedding w.proj.ker.subtype :=
    IsClosedEmbedding.subtypeVal (p := fun x => x ∈ w.proj.ker) closed
  exact hi.comp hj

end
end ACSP.Detection.FactorFamily
