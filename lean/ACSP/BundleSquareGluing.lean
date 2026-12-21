import ACSP.BundleSquare

/-! # Gluing the maps induced by a bilinear product on a line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {L M N : X.Modules} {U V W : X.Opens}

namespace SectionProduct
variable (P : SectionProduct L M) (B : SectionProduct L N)

theorem restrict_twice (M : X.Modules) (a : V ≤ U) (b : W ≤ V) (x : Γ(M,U)) :
    M.presheaf.map (homOfLE b).op (M.presheaf.map (homOfLE a).op x) =
      M.presheaf.map (homOfLE (b.trans a)).op x := by
  rw [← Functor.map_comp_apply]
  rfl

def framed (U : X.Opens) := {V : X.Opens // V ≤ U ∧ P.TrivialOn V}

theorem covers (h : P.IsSquare) (U : X.Opens) :
    U ≤ ⨆ i : P.framed U, i.val := by
  intro x hx
  obtain ⟨V,hxV,t⟩ := h x
  exact Opens.mem_iSup.mpr ⟨⟨U ⊓ V,inf_le_left,t _ inf_le_right⟩,hx,hxV⟩

theorem check_local (h : P.IsSquare) {x y : Γ(N,U)}
    (eq : ∀ V : X.Opens, ∀ a : V ≤ U, P.TrivialOn V →
      N.presheaf.map (homOfLE a).op x = N.presheaf.map (homOfLE a).op y) : x = y := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  exact F.eq_of_locally_eq' (fun i : P.framed U => i.val) U
    (fun i => homOfLE i.property.1) (P.covers h U) x y
    (fun i => eq _ i.property.1 i.property.2)

def localMap (t : P.TrivialOn U) : Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) :=
  (TensorProduct.lift (B.mul U)).comp (P.tensor t).symm.toLinearMap

theorem localMap_mul (t : P.TrivialOn U) (x y : Γ(L,U)) :
    P.localMap B t (P.mul U x y) = B.mul U x y := by
  rw [← P.tensor_mul t x y]
  change TensorProduct.lift (B.mul U) ((P.tensor t).symm ((P.tensor t) _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem localMap_res (a : V ≤ U) (t : P.TrivialOn U) (u : P.TrivialOn V) (x : Γ(M,U)) :
    N.presheaf.map (homOfLE a).op (P.localMap B t x) =
      P.localMap B u (M.presheaf.map (homOfLE a).op x) := by
  obtain ⟨y,z,rfl⟩ := P.pure t x
  rw [P.localMap_mul,B.res,P.res,P.localMap_mul]

theorem glue_maps (h : P.IsSquare) (x : Γ(M,U)) :
    ∃ y : Γ(N,U), ∀ V : X.Opens, ∀ a : V ≤ U, ∀ t : P.TrivialOn V,
      N.presheaf.map (homOfLE a).op y =
        P.localMap B t (M.presheaf.map (homOfLE a).op x) := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  let f (i : P.framed U) := P.localMap B i.property.2
    (M.presheaf.map (homOfLE i.property.1).op x)
  have compat (i j : P.framed U) :
      N.presheaf.map (homOfLE (inf_le_left : i.val ⊓ j.val ≤ i.val)).op (f i) =
        N.presheaf.map (homOfLE (inf_le_right : i.val ⊓ j.val ≤ j.val)).op (f j) := by
    apply P.check_local h
    intro W a t
    unfold f
    rw [restrict_twice,restrict_twice,P.localMap_res B _ _ t,P.localMap_res B _ _ t,
      restrict_twice,restrict_twice]
  obtain ⟨y,hy⟩ := (F.existsUnique_gluing' (fun i : P.framed U => i.val) U
    (fun i => homOfLE i.property.1) (P.covers h U) f compat).exists
  exact ⟨y,fun V a t => hy ⟨V,a,t⟩⟩

end SectionProduct
end
end ACSP.Inversion.ProjectivePair.Cech
