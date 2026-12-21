import ACSP.SheafInversion
import ACSP.CechFrame

/-! # A single sheaf morphism gives compatible actions on all intersections -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {M : X.Modules}
    (φ : M ⟶ (Scheme.Modules.pushforward s).obj M)
    (D : Atlas X s o)
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    (over : s ≫ p = p) {inv : s ≫ s = 𝟙 X}

omit [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] in
theorem region_stable (J : Finset X) : region D J ≤ s ⁻¹ᵁ region D J := by
  intro x hx
  change s x ∈ ((⨅ i : J, D.U i.val : X.Opens) : Set X)
  change x ∈ ((⨅ i : J, D.U i.val : X.Opens) : Set X) at hx
  rw [Opens.coe_iInf,Set.mem_iInter] at hx ⊢
  exact fun i => (D.stable i.val x).mpr (hx i)

theorem face_action {n : ℕ} (J : D.faces n) :
    onFace D inv J = s.appLE _ _ (region_stable D J.val) := by
  apply Spec.map_injective
  apply (cancel_mono (affine_intersection D J).fromSpec).mp
  exact (onFace_spec D inv J).1.trans
    (IsAffineOpen.SpecMap_appLE_fromSpec s (affine_intersection D J)
      (affine_intersection D J) (region_stable D J.val)).symm

omit [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] in
theorem chart_stable : D.U o ≤ s ⁻¹ᵁ D.U o :=
  fun x h => (D.stable o x).mpr h

def chartMap : Γ(X,D.U o) ⟶ Γ(X,D.U o) := s.appLE _ _ (chart_stable D)

omit [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] in
theorem chart_spec :
    Spec.map (chartMap D) ≫ (D.affine o).fromSpec = (D.affine o).fromSpec ≫ s :=
  IsAffineOpen.SpecMap_appLE_fromSpec s (D.affine o) (D.affine o) (chart_stable D)

omit [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))] in
theorem act_scale (a : Γ(X,D.U o)) (x : term p M D {o}) :
    actOn φ over (region_stable D {o}) (scale p M D a x) =
      scale p M D ((chartMap D).hom a) (actOn φ over (region_stable D {o}) x) := by
  let i := (homOfLE (singleton_le D)).op
  have e : X.presheaf.map i ≫ s.appLE _ _ (region_stable D {o}) =
      chartMap D ≫ X.presheaf.map i := by
    rw [Scheme.Hom.map_appLE,chartMap,Scheme.Hom.appLE_map]
  have eq := congrArg (fun g : Γ(X,D.U o) ⟶ Γ(X,region D {o}) => g.hom a) e
  change pullSection φ (region_stable D {o}) (X.presheaf.map i a • x) = _
  rw [pull_smul]
  exact congrArg (fun b : Γ(X,region D {o}) => b • pullSection φ (region_stable D {o}) x) eq

def symmetry (lin : Linearized φ inv) (ev : term p M D {o} →ₗ[k] k)
    (fixed : ∀ x, ev (actOn φ over (region_stable D {o}) x) = ev x) :
    Symmetry p M D inv where
  act J := actOn φ over (region_stable D J)
  twice J := actOn_twice φ over lin (region_stable D J)
  natural h x := actOn_res φ over _ _ (region_anti D h) x
  semi J a x := by
    have e := pull_smul φ (region_stable D J.val) a x
    rw [face_action]
    exact e
  ev := ev
  fixed := fixed

end
end ACSP.Inversion.ProjectivePair.Cech
