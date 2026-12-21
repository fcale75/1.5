import ACSP.SectionGeneration

/-! # Vanishing of an external product on a trivializing open

After choosing a frame on the second factor, the product bundle on
that open is the pullback from the first. This identifies the locus
where the product generates with the preimage of that locus upstairs. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

namespace LocalFrameMap

theorem generates_iff {P : X.Modules} {W : X.Opens} (a : M ⟶ P)
    (bij : ∀ Z ≤ W, Function.Bijective (a.app Z)) (x : X) (u : Γ(M,W)) :
    GeneratesNear P x (a.app W u) ↔ GeneratesNear M x u := by
  have test (Z : X.Opens) (z : Z ≤ W) :
      TensorFrame.Generator Γ(X,Z) (res P z (a.app W u)) ↔
      TensorFrame.Generator Γ(X,Z) (res M z u) := by
    rw [← naturality]
    unfold TensorFrame.Generator
    have e : (fun c : Γ(X,Z) => c • a.app Z (res M z u)) =
        a.app Z ∘ (fun c : Γ(X,Z) => c • res M z u) :=
      funext fun c => (a.app_smul c _).symm
    rw [e]
    exact (bij Z z).of_comp_iff' _
  constructor
  · rintro ⟨T,h,hx,gen⟩
    exact ⟨T,h,hx,fun Z b => (test Z (b.trans h)).mp (gen Z b)⟩
  · rintro ⟨T,h,hx,gen⟩
    exact ⟨T,h,hx,fun Z b => (test Z (b.trans h)).mpr (gen Z b)⟩

variable (f : X ⟶ Y) {W : X.Opens}

def productLocal (f : X ⟶ Y) (L : Y.Modules) (W : X.Opens)
    (u : Γ(L,⊤)) : Γ((Scheme.Modules.pullback f).obj L,W) :=
  res _ (show W ≤ f ⁻¹ᵁ ⊤ from fun _ _ => trivial) (pullSection f L ⊤ u)

theorem product_near (line : LineBundle L) (x : X) (hx : x ∈ W)
    (e : onOpen ((Scheme.Modules.pullback f).obj L) W ≅ onOpen M W)
    (u : Γ(L,⊤)) (v : Γ(M,W))
    (eq : e.hom.app W ((toOpen _ W).app W (productLocal f L W u)) = (toOpen M W).app W v) :
    GeneratesNear M x v ↔ GeneratesNear L (f x) u := by
  rw [← generates_iff (toOpen M W) (fun _ h => toOpen_bijective _ h),← eq,
    generates_iff e.hom (fun _ _ => ConcreteCategory.bijective_of_isIso _),
    generates_iff (toOpen _ W) (fun _ h => toOpen_bijective _ h)]
  unfold productLocal res
  rw [generates_restrict _ x hx]
  exact alongSection_near (Iso.refl ((Scheme.Modules.pullback f).obj L)) line x
    (show f x ∈ (⊤ : Y.Opens) from trivial) u

end LocalFrameMap
end
end ACSP.Inversion.ProjectivePair.Cech
