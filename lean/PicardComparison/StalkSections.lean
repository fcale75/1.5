import PicardLines

/-! # Sections of a line bundle on the stalks as an ordinary presheaf of modules -/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
variable {X : Scheme.{0}} (L : X.Line) {U V : X.Opens}

abbrev Sec (L : X.Line) (U : X.Opens) := L.toMod.Sec U

local instance sectionsModule (L : X.Line) (U : X.Opens) : Module Γ(X,U) (Sec L U) :=
  Module.compHom _ (X.secEquiv U).toRingHom

def val (s : Sec L U) (x : X) (hx : x ∈ U) : X.Os x := s x ⟨hx⟩

theorem sec_ext {s t : Sec L U} (h : ∀ (x : X) (hx : x ∈ U), val L s x hx = val L t x hx) :
    s = t := by
  ext x hx
  exact h x hx.down

theorem val_smul (a : Γ(X,U)) (s : Sec L U) (x : X) (hx : x ∈ U) :
    val L (a • s) x hx = X.germOs U x hx a * val L s x hx := rfl

def rest (h : V ≤ U) (s : Sec L U) : Sec L V := L.toMod.res (homOfLE h) s

theorem rest_smul (h : V ≤ U) (a : Γ(X,U)) (s : Sec L U) :
    rest L h (a • s) = X.presheaf.map (homOfLE h).op a • rest L h s := by
  apply sec_ext
  intro x hx
  change val L (a • s) x (h hx) = _
  rw [val_smul,val_smul,X.germOs_res]
  rfl

def pre : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X,U.unop) (Sec L U.unop)
  map {U V} i := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (LineHom.scalar (X := X) (leOfHom i.unop))).obj
      (ModuleCat.of Γ(X,V.unop) (Sec L V.unop))) {
    toFun := rest L (leOfHom i.unop)
    map_add' := fun _ _ => rfl
    map_smul' := rest_smul L (leOfHom i.unop) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

def make {s : X.Raw} (h : L.RegOn U s) : Sec L U :=
  (show L.sheets.RegOn U s from h).sec

theorem regular (s : Sec L U) : L.RegOn U s.extend := s.regOn_extend

theorem glue (ι : Type) (W : ι → X.Opens) (s : ∀ i, Sec L (W i))
    (hs : ∀ i j, rest L (inf_le_left : W i ⊓ W j ≤ _) (s i) = rest L inf_le_right (s j)) :
    ∃! t : Sec L (⨆ i, W i), ∀ i, rest L (le_iSup W i) t = s i := by
  classical
  have mem (x : X) (h : x ∈ ⨆ i, W i) : ∃ i, x ∈ W i := Opens.mem_iSup.mp h
  let a : X.Raw := fun x => if h : x ∈ ⨆ i, W i then
    val L (s (mem x h).choose) x (mem x h).choose_spec else 0
  have eq (i : ι) (x : X) (h : x ∈ W i) : a x = val L (s i) x h := by
    have hx := (le_iSup W i) h
    dsimp only [a]
    rw [dite_eq_left hx]
    let j := (mem x hx).choose
    have hj : x ∈ W j := (mem x hx).choose_spec
    exact congrArg (fun z : Sec L (W j ⊓ W i) => val L z x ⟨hj,h⟩) (hs j i)
  have ha : L.RegOn (⨆ i, W i : X.Opens) a := by
    intro x hx
    obtain ⟨i,hi⟩ := mem x hx
    apply LineBundle.RegAt.congr ((regular L (s i)) hi)
    filter_upwards [(W i).isOpen.mem_nhds hi] with y hy
    exact ((s i).extend_of_mem hy).trans (eq i y hy).symm
  refine ⟨make L ha,fun i => sec_ext L (eq i),?_⟩
  intro t ht
  apply sec_ext
  intro x hx
  obtain ⟨i,hi⟩ := mem x hx
  exact (congrArg (fun z : Sec L (W i) => val L z x hi) (ht i)).trans (eq i x hi).symm

theorem sheaf_condition : TopCat.Presheaf.IsSheaf (X := X) (pre L).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι W s hs
  exact glue L ι W s hs

def bundle : X.Modules :=
  show SheafOfModules X.ringCatSheaf from ⟨pre L,sheaf_condition L⟩

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines
