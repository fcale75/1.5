import ACSP.BundleSquareGluing

/-! # Evaluating a sheaf map on a local frame -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M P : X.Modules} {U V W : X.Opens}

abbrev res (M : X.Modules) (a : V ≤ U) := M.presheaf.map (homOfLE a).op

def FrameOn (M : X.Modules) (U : X.Opens) (e : Γ(M,U)) : Prop :=
  ∀ (V : X.Opens) (a : V ≤ U), TensorFrame.Generator Γ(X,V) (res M a e)

/-- The target is determined by its restriction to U. -/
def FromOpen (P : X.Modules) (U : X.Opens) : Prop :=
  ∀ V : X.Opens, Function.Bijective (res P (inf_le_left : V ⊓ U ≤ V))

variable {e : Γ(M,U)} (he : FrameOn M U e) (t : Γ(P,U))

def localMap (he : FrameOn M U e) (t : Γ(P,U)) (a : V ≤ U) :
    Γ(M,V) →ₗ[Γ(X,V)] Γ(P,V) :=
  (LinearMap.toSpanSingleton Γ(X,V) Γ(P,V) (res P a t)).comp
    (TensorFrame.trivialize (res M a e) (he V a)).symm.toLinearMap

theorem localMap_apply (a : V ≤ U) (c : Γ(X,V)) :
    localMap he t a (c • res M a e) = c • res P a t := by
  have eq : (TensorFrame.trivialize (res M a e) (he V a)).symm (c • res M a e) = c :=
    (TensorFrame.trivialize (res M a e) (he V a)).symm_apply_apply c
  exact congrArg (fun b : Γ(X,V) => b • res P a t) eq

theorem localMap_res (a : V ≤ U) (b : W ≤ V) (x : Γ(M,V)) :
    res P b (localMap he t a x) = localMap he t (b.trans a) (res M b x) := by
  obtain ⟨c,rfl⟩ := (he V a).2 x
  rw [localMap_apply]
  unfold res
  rw [M.map_smul,P.map_smul,SectionProduct.restrict_twice,SectionProduct.restrict_twice]
  exact (localMap_apply he t (b.trans a) _).symm

variable (hp : FromOpen P U)
theorem chosen (V : X.Opens) (y : Γ(P,V ⊓ U)) :
    res P inf_le_left ((hp V).surjective y).choose = y :=
  ((hp V).surjective y).choose_spec

def extend (he : FrameOn M U e) (t : Γ(P,U)) (hp : FromOpen P U) (V : X.Opens) :
    Γ(M,V) →ₗ[Γ(X,V)] Γ(P,V) where
  toFun x := (hp V).surjective (localMap he t inf_le_right (res M inf_le_left x)) |>.choose
  map_add' := by
    intro x y
    apply (hp V).1
    rw [chosen hp V,map_add,map_add,map_add,chosen hp V,chosen hp V]
  map_smul' := by
    intro c x
    apply (hp V).1
    rw [chosen hp V]
    unfold res
    rw [M.map_smul,P.map_smul]
    rw [chosen hp V,map_smul]
    rfl

theorem extend_eq (V : X.Opens) (x : Γ(M,V)) :
    res P (inf_le_left : V ⊓ U ≤ V) (extend he t hp V x) =
      localMap he t inf_le_right (res M inf_le_left x) :=
  ((hp V).surjective _).choose_spec

theorem extend_res (a : W ≤ V) (x : Γ(M,V)) :
    extend he t hp W (res M a x) = res P a (extend he t hp V x) := by
  apply (hp W).1
  let b : W ⊓ U ≤ V ⊓ U := inf_le_inf_right U a
  rw [extend_eq]
  have eq (y : Γ(P,V)) : res P inf_le_left (res P a y) = res P b (res P inf_le_left y) := by
    unfold res
    rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]
  rw [eq,extend_eq,localMap_res]
  unfold res
  rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]

def lift (he : FrameOn M U e) (t : Γ(P,U)) (hp : FromOpen P U) : M ⟶ P :=
  show SheafOfModules.Hom M P from ⟨{
    app := fun V => ModuleCat.ofHom (extend he t hp V.unop)
    naturality := by
      intro V W i
      ext x
      exact extend_res he t hp (leOfHom i.unop) x }⟩

theorem lift_val : (lift he t hp).app U e = t := by
  change extend he t hp U e = t
  apply (hp U).1
  rw [extend_eq]
  simpa only [one_smul] using localMap_apply he t (inf_le_right : U ⊓ U ≤ U) 1

theorem naturality (f : M ⟶ P) (a : V ≤ U) (x : Γ(M,U)) :
    f.app V (res M a x) = res P a (f.app U x) :=
  congrArg (fun m : Γ(M,U) ⟶ Γ(P,V) => m x) (f.mapPresheaf.naturality (homOfLE a).op)

include he hp in
theorem universal : Function.Bijective (fun f : M ⟶ P => f.app U e) := by
  refine ⟨?_,fun t => ⟨lift he t hp,lift_val he t hp⟩⟩
  intro f g eq
  change f.app U e = g.app U e at eq
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  apply (hp V).1
  rw [← naturality,← naturality]
  obtain ⟨a,h⟩ := (he (V ⊓ U) inf_le_right).2 (res M inf_le_left x)
  rw [← h,f.app_smul,g.app_smul,naturality,naturality,eq]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
