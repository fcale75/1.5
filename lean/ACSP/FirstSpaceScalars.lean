import ACSP.FirstSpaceMaps

/-! # The action of the base algebra on a sheaf and its cohomology -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules TensorProduct
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
set_option maxHeartbeats 900000

namespace FirstSpace
variable {C D E : FirstSpace k}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

structure Coefficients (D : FirstSpace k) (A : Type) [CommRing A] [Algebra k A] where
  sections : A →+* Γ(D.X,⊤)
  extendsK : ∀ t : k, sections (algebraMap k A t) =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ D.p.appTop).hom t

namespace Coefficients
variable (P : Coefficients D A)

def localMap (U : D.X.Opens) : A →+* Γ(D.X,U) :=
  (D.X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp P.sections

omit [CharP k 2] in
theorem restrict {U V : D.X.Opens} (h : V ≤ U) (a : A) :
    D.X.presheaf.map (homOfLE h).op (P.localMap U a) = P.localMap V a := by
  change D.X.presheaf.map (homOfLE h).op
    (D.X.presheaf.map (homOfLE le_top).op (P.sections a)) = _
  rw [← Functor.map_comp_apply]
  rfl

def multiply (a : A) : D.L ⟶ D.L :=
  show SheafOfModules.Hom D.L D.L from ⟨{
    app := fun U => ModuleCat.ofHom ((P.localMap U.unop a) •
      (LinearMap.id : Γ(D.L,U.unop) →ₗ[Γ(D.X,U.unop)] Γ(D.L,U.unop)))
    naturality := by
      intro U V f
      ext x
      have h : V.unop ≤ U.unop := leOfHom f.unop
      change P.localMap V.unop a • (show Γ(D.L,V.unop) from D.L.presheaf.map (homOfLE h).op x) =
        D.L.presheaf.map (homOfLE h).op (P.localMap U.unop a • (show Γ(D.L,U.unop) from x))
      rw [D.L.map_smul,P.restrict h] }⟩

omit [CharP k 2] in
theorem app (a : A) (U : D.X.Opens) (x : Γ(D.L,U)) :
    (P.multiply a).app U x = P.localMap U a • x := rfl

omit [CharP k 2] in
theorem product (a b : A) : P.multiply (a*b) = P.multiply b ≫ P.multiply a := by
  ext U x
  change (P.multiply _).app U x = (P.multiply a).app U ((P.multiply b).app U x)
  rw [app,app,app,map_mul,mul_smul]

def action : A →+* Module.End k D.H1 where
  toFun a := firstMap D.p D.D (P.multiply a)
  map_one' := by
    have e : P.multiply 1 = 𝟙 D.L := by
      ext U x
      rw [app,map_one,one_smul]
      rfl
    rw [e]
    exact LinearMap.ext (firstMap_identity D.p D.D D.L)
  map_mul' a b := by
    rw [P.product]
    exact LinearMap.ext fun x =>
      (firstMap_comp D.p D.D (P.multiply b) (P.multiply a) x).symm
  map_zero' := by
    have e : P.multiply 0 = 0 := by
      ext U x
      rw [app,map_zero,zero_smul]
      rfl
    rw [e]
    apply LinearMap.ext
    intro x
    have h := firstMap_sum (p := D.p) D.D (0 : D.L ⟶ D.L) 0 x
    rw [zero_add (0 : D.L ⟶ D.L)] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  map_add' a b := by
    have e : P.multiply (a+b) = P.multiply a + P.multiply b := by
      ext U x
      rw [app,map_add,add_smul,Hom.add_app]
      rfl
    rw [e]
    exact LinearMap.ext (firstMap_sum D.D _ _)

theorem constant (t : k) (x : D.H1) : P.action (algebraMap k A t) x = t • x := by
  have e : P.multiply (algebraMap k A t) = scalarMap D.p D.L t := by
    ext U y
    rw [app,localMap,RingHom.comp_apply,P.extendsK]
    rfl
  change firstMap D.p D.D _ x = _
  rw [e,firstMap_scalar]

end Coefficients
end FirstSpace
end
end ACSP.Inversion.ProjectivePair.Cech
