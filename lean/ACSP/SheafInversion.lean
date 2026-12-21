import ACSP.CechInversion

/-! # An action on sections induced by a morphism to the direct image -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {M : X.Modules}
    (φ : M ⟶ (Scheme.Modules.pushforward s).obj M)
    {U V W : X.Opens}

def pullSection (h : V ≤ s ⁻¹ᵁ U) : Γ(M,U) ⟶ Γ(M,V) :=
  φ.app U ≫ M.presheaf.map (homOfLE h).op

theorem pull_smul (h : V ≤ s ⁻¹ᵁ U) (a : Γ(X,U)) (x : Γ(M,U)) :
    pullSection φ h (a • x) = s.appLE U V h a • pullSection φ h x := by
  have eq := congrArg (fun y : Γ((Scheme.Modules.pushforward s).obj M,U) =>
    M.presheaf.map (homOfLE h).op y) (φ.app_smul a x)
  refine eq.trans ?_
  change M.presheaf.map (homOfLE h).op (s.app U a • (show Γ(M,s ⁻¹ᵁ U) from φ.app U x)) = _
  rw [M.map_smul]
  rfl

theorem pull_res (h : V ≤ s ⁻¹ᵁ U) (g : W ≤ V) (x : Γ(M,U)) :
    M.presheaf.map (homOfLE g).op (pullSection φ h x) = pullSection φ (g.trans h) x := by
  change M.presheaf.map (homOfLE g).op (M.presheaf.map (homOfLE h).op (φ.app U x)) = _
  erw [← Functor.map_comp_apply]
  rfl

theorem res_pull (g : V ≤ U) (h : W ≤ s ⁻¹ᵁ V) (h' : W ≤ s ⁻¹ᵁ U)
    (x : Γ(M,U)) :
    pullSection φ h (M.presheaf.map (homOfLE g).op x) = pullSection φ h' x := by
  have nat := φ.mapPresheaf.naturality (homOfLE g).op
  change M.presheaf.map (homOfLE g).op ≫ φ.app V =
    φ.app U ≫ M.presheaf.map ((Opens.map s.base).map (homOfLE g)).op at nat
  unfold pullSection
  erw [← ConcreteCategory.comp_apply,← Category.assoc,nat,Category.assoc,← Functor.map_comp]
  rfl

theorem app_scalars (over : s ≫ p = p) (h : U ≤ s ⁻¹ᵁ U) (a : k) :
    s.appLE U U h (scalars p U a) = scalars p U a := by
  have e : p.appTop ≫ s.appTop = p.appTop := by rw [← Scheme.Hom.comp_appTop,over]
  have e' : X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ s.appLE U U h =
      s.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
    rw [Scheme.Hom.map_appLE]
    rfl
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have f : (b ≫ p.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ≫
      s.appLE U U h = b ≫ p.appTop ≫ X.presheaf.map (homOfLE le_top).op := by
    rw [Category.assoc,Category.assoc,e',← Category.assoc p.appTop,e]
  exact congrArg (fun t : CommRingCat.of k ⟶ Γ(X,U) => t.hom a) f

def actOn (over : s ≫ p = p) (h : U ≤ s ⁻¹ᵁ U) : Sections p M U →ₗ[k] Sections p M U where
  toFun := pullSection φ h
  map_add' := map_add _
  map_smul' a x := by
    change pullSection φ h (scalars p U a • x) = scalars p U a • pullSection φ h x
    rw [pull_smul,app_scalars over]

theorem actOn_res (over : s ≫ p = p) (h : U ≤ s ⁻¹ᵁ U) (g : V ≤ s ⁻¹ᵁ V) (le : V ≤ U)
    (x : Sections p M U) :
    actOn φ over g (restrict p M le x) = restrict p M le (actOn φ over h x) := by
  change pullSection φ g (M.presheaf.map (homOfLE le).op x) =
    M.presheaf.map (homOfLE le).op (pullSection φ h x)
  rw [pull_res,res_pull φ le g (le.trans h)]

theorem twiceLE (inv : s ≫ s = 𝟙 X) (U : X.Opens) : U ≤ s ⁻¹ᵁ (s ⁻¹ᵁ U) := by
  intro z hz
  change s (s z) ∈ U
  rw [← Scheme.Hom.comp_apply,inv]
  exact hz

def Linearized (inv : s ≫ s = 𝟙 X) : Prop :=
  ∀ (U : X.Opens) (x : Γ(M,U)), pullSection φ (twiceLE inv U) (φ.app U x) = x

theorem actOn_twice (over : s ≫ p = p) {inv : s ≫ s = 𝟙 X} (lin : Linearized φ inv)
    (h : U ≤ s ⁻¹ᵁ U) : Function.Involutive (actOn φ over h) := by
  intro x
  change pullSection φ h (M.presheaf.map (homOfLE h).op (φ.app U x)) = x
  exact (res_pull φ h h (twiceLE inv U) (φ.app U x)).trans (lin U x)

end
end ACSP.Inversion.ProjectivePair.Cech
