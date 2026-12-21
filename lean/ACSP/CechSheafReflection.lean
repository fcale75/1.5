import ACSP.CechSheafMap

/-! # Equivariance of products on cocycles -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o)
    {L M P : X.Modules} {U : X.Opens}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {inv : s ≫ s = 𝟙 X}

variable {over : s ≫ p = p}

def Equivariant (f : L ⟶ M) (α : L ⟶ (Scheme.Modules.pushforward s).obj L)
    (η : M ⟶ (Scheme.Modules.pushforward s).obj M) : Prop :=
  f ≫ η = α ≫ (Scheme.Modules.pushforward s).map f

theorem equivariant_sections {f : L ⟶ M} (h : Equivariant f α η)
    (g : U ≤ s ⁻¹ᵁ U) (x : Sections p L U) :
    actOn η over g (onSections p f U x) = onSections p f U (actOn α over g x) := by
  have he := congrArg (fun a : L ⟶ (Scheme.Modules.pushforward s).obj M => a.app U x) h
  have nat := onSections_restrict p f g (α.app U x)
  change M.presheaf.map (homOfLE g).op (η.app U (f.app U x)) = _
  refine Eq.trans ?_ nat.symm
  exact congrArg (fun a : Γ((Scheme.Modules.pushforward s).obj M,U) =>
    M.presheaf.map (homOfLE g).op a) he

variable {p}

def onOpenSets (η : M ⟶ (Scheme.Modules.pushforward s).obj M)
    (over : s ≫ p = p) (n : ℕ) : group p M D n →ₗ[k] group p M D n where
  toFun c J := actOn η over (region_stable D J.val) (c J)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a c := funext fun J => map_smul (actOn η over (region_stable D J.val)) a (c J)

theorem read_onOpenSets (n : ℕ) (J : Finset X) (c : group p M D n) :
    readAt p M D n J (onOpenSets D η over n c) =
      actOn η over (region_stable D J) (readAt p M D n J c) := by
  unfold readAt
  split
  · rfl
  · exact (map_zero _).symm

theorem onOpenSets_d (n : ℕ) (c : group p M D n) :
    d p M D n (onOpenSets D η over n c) = onOpenSets D η over (n+1) (d p M D n c) := by
  funext J
  change d p M D n (onOpenSets D η over n c) J =
    actOn η over (region_stable D J.val) (d p M D n c J)
  simp only [d_apply,map_sum,read_onOpenSets,res]
  exact Finset.sum_congr rfl fun _ _ => (actOn_res η over _ _ _ _).symm

def reflectCycles (η : M ⟶ (Scheme.Modules.pushforward s).obj M)
    (over : s ≫ p = p) : cycles p D M →ₗ[k] cycles p D M :=
  (onOpenSets D η over 1).restrict (by
    intro x hx
    rw [LinearMap.mem_ker,onOpenSets_d,LinearMap.mem_ker.mp hx,map_zero])

theorem map_reflect {f : L ⟶ M} (h : Equivariant f α η) (w : cycles p D L) :
    reflectCycles D η over (onCycles p D f w) =
      onCycles p D f (reflectCycles D α over w) :=
  Subtype.ext (funext fun J => equivariant_sections p (over := over) h
    (region_stable D J.val) (w.val J))

theorem Equivariant.comp {f : L ⟶ M} {g : M ⟶ P} {β : P ⟶ (Scheme.Modules.pushforward s).obj P}
    (h : Equivariant f α η) (h' : Equivariant g η β) :
    Equivariant (f ≫ g) α β := by
  unfold Equivariant at *
  rw [Category.assoc,h',← Category.assoc,h,Category.assoc,CategoryTheory.Functor.map_comp]

end
end ACSP.Inversion.ProjectivePair.Cech
