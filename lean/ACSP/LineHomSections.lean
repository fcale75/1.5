import ACSP.LineAtlasGlue

/-! # Local homomorphisms of sheaves of modules -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineHom

def compatible (M N : X.Modules) (U : X.Opens) :
    AddSubgroup (∀ V : {V : X.Opens // V ≤ U}, Γ(M,V.val) →ₗ[Γ(X,V.val)] Γ(N,V.val)) where
  carrier := {f | ∀ V h T (a : T ≤ V) x,
    LocalFrameMap.res N a (f ⟨V,h⟩ x) = f ⟨T,a.trans h⟩ (LocalFrameMap.res M a x)}
  zero_mem' := by
    intro V h T a x
    exact map_zero _
  add_mem' := by
    intro f g hf hg V h T a x
    exact (map_add (LocalFrameMap.res N a).hom (f ⟨V,h⟩ x) (g ⟨V,h⟩ x)).trans (congrArg₂ (· + ·) (hf V h T a x) (hg V h T a x))
  neg_mem' := by
    intro f hf V h T a x
    exact (map_neg (LocalFrameMap.res N a).hom (f ⟨V,h⟩ x)).trans (congrArg Neg.neg (hf V h T a x))

abbrev Sec (M N : X.Modules) (U : X.Opens) := ↥(compatible M N U)

def scalar (a : V ≤ U) : Γ(X,U) →+* Γ(X,V) := (X.presheaf.map (homOfLE a).op).hom

theorem scalar_comp (h : V ≤ U) (a : T ≤ V) (r : Γ(X,U)) :
    scalar a (scalar h r) = scalar (a.trans h) r :=
  SectionProduct.restrict_twice (functions X) h a r

theorem scalar_id (r : Γ(X,U)) : scalar le_rfl r = r :=
  LineAtlas.restrict_id (M := functions X) r

theorem section_ext {f g : Sec M N U} (e : ∀ V h, f.val ⟨V,h⟩ = g.val ⟨V,h⟩) : f = g :=
  Subtype.ext (funext fun V => e V.val V.property)

instance scale : SMul Γ(X,U) (Sec M N U) where
  smul r f := ⟨fun V => scalar V.property r • f.val V,by
    intro V h T a x
    change LocalFrameMap.res N a (scalar h r • f.val ⟨V,h⟩ x) =
      scalar (a.trans h) r • f.val ⟨T,a.trans h⟩ (LocalFrameMap.res M a x)
    rw [← f.property V h T a x,← scalar_comp h a]
    exact N.map_smul _ _ _⟩

theorem smul_val (r : Γ(X,U)) (f : Sec M N U) (h : V ≤ U) :
    (r • f : Sec M N U).val ⟨V,h⟩ = scalar h r • f.val ⟨V,h⟩ := rfl

instance moduleSec : Module Γ(X,U) (Sec M N U) where
  one_smul f := by
    apply section_ext
    intro V h
    rw [smul_val,map_one,one_smul]
  mul_smul r s f := by
    apply section_ext
    intro V h
    rw [smul_val,smul_val,smul_val,map_mul,mul_smul]
  smul_zero r := by
    apply section_ext
    intro V h
    exact smul_zero (scalar h r)
  smul_add r f g := by
    apply section_ext
    intro V h
    exact smul_add (scalar h r) (f.val ⟨V,h⟩) (g.val ⟨V,h⟩)
  add_smul r s f := by
    apply section_ext
    intro V h
    rw [smul_val,map_add]
    exact add_smul _ _ _
  zero_smul f := by
    apply section_ext
    intro V h
    rw [smul_val,map_zero]
    exact zero_smul _ _

end LineHom
end
end ACSP.Inversion.ProjectivePair.Cech
