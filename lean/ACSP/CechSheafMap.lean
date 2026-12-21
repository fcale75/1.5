import ACSP.InversionCechClass

/-! # Maps of Čech complexes induced by morphisms of sheaves -/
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

variable (f : L ⟶ M)

def onSections (U : X.Opens) : Sections p L U →ₗ[k] Sections p M U where
  toFun := f.app U
  map_add' := map_add _
  map_smul' a x := f.app_smul (scalars p U a) x

theorem onSections_restrict {V : X.Opens} (h : V ≤ U) (x : Sections p L U) :
    onSections p f V (restrict p L h x) = restrict p M h (onSections p f U x) :=
  congrArg (fun g : Γ(L,U) ⟶ Γ(M,V) => g x) (f.mapPresheaf.naturality (homOfLE h).op)

def onTerms (n : ℕ) : group p L D n →ₗ[k] group p M D n where
  toFun c J := onSections p f (region D J.val) (c J)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' a c := funext fun J => map_smul (onSections p f (region D J.val)) a (c J)

theorem read_onTerms (n : ℕ) (J : Finset X) (c : group p L D n) :
    readAt p M D n J (onTerms p D f n c) =
      onSections p f (region D J) (readAt p L D n J c) := by
  unfold readAt
  split
  · rfl
  · exact (map_zero _).symm

theorem map_d (n : ℕ) (c : group p L D n) :
    d p M D n (onTerms p D f n c) = onTerms p D f (n+1) (d p L D n c) := by
  funext J
  change d p M D n (onTerms p D f n c) J =
    onSections p f (region D J.val) (d p L D n c J)
  simp only [d_apply,map_sum,res,onSections_restrict,read_onTerms]

abbrev cycles (M : X.Modules) := (d p M D 1).ker

variable [CharP k 2] in
def delta (M : X.Modules) : group p M D 0 →ₗ[k] cycles p D M :=
  (d p M D 0).codRestrict _ (fun x => LinearMap.mem_ker.mpr (square p M D 0 x))

def onCycles : cycles p D L →ₗ[k] cycles p D M :=
  (onTerms p D f 1).restrict (by
    intro x hx
    rw [LinearMap.mem_ker,map_d,LinearMap.mem_ker.mp hx,map_zero])

variable [CharP k 2] in
theorem map_delta (c : group p L D 0) :
    onCycles p D f (delta p D L c) = delta p D M (onTerms p D f 0 c) :=
  Subtype.ext (map_d p D f 0 c).symm

theorem map_composite (g : M ⟶ P) (w : cycles p D L) :
    onCycles p D (f ≫ g) w = onCycles p D g (onCycles p D f w) := rfl

theorem onSections_scale (a : Γ(X,D.U o)) (x : term p L D {o}) :
    onSections p f (region D {o}) (scale p L D a x) =
      scale p M D a (onSections p f (region D {o}) x) :=
  f.app_smul _ x

end
end ACSP.Inversion.ProjectivePair.Cech
