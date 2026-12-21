import ACSP.SheafConstant

/-! # The product with sections on the first factor

A basis of Y realizes Y tensored with the line bundle M as a finite
direct sum. The reflection on the second factor acts on each copy.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {M P : X.Modules} {D : Atlas X s o}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {over : s ≫ p = p} {I Y : Type} [Fintype I] [AddCommGroup Y] [Module k Y]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

abbrev copies (M : X.Modules) (I : Type) [Fintype I] : X.Modules := ⨁ (fun _ : I => M)

def copyIn (M : X.Modules) (i : I) : M ⟶ copies M I := biproduct.ι (fun _ : I => M) i
def copyOut (M : X.Modules) (i : I) : copies M I ⟶ M := biproduct.π (fun _ : I => M) i

def copyReflect (η : M ⟶ (Scheme.Modules.pushforward s).obj M) (I : Type) [Fintype I] :
    copies M I ⟶ (Scheme.Modules.pushforward s).obj (copies M I) :=
  biproduct.desc fun i => η ≫ (Scheme.Modules.pushforward s).map (copyIn M i)

theorem copy_equivariant (i : I) : Equivariant (copyIn M i) η (copyReflect η I) :=
  biproduct.ι_desc (fun t : I => η ≫ (Scheme.Modules.pushforward s).map (copyIn M t)) i

variable (b : Basis I k Y) (C : SquareChart η D over)
def multiplyBy (p : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules) (b : Basis I k Y)
    (y : Y) : M ⟶ copies M I :=
  ∑ i, scalarMap p M (b.coord i y) ≫ copyIn M i

theorem multiplyBy_equivariant (over : s ≫ p = p) (y : Y) :
    Equivariant (multiplyBy p M b y) η (copyReflect η I) := by
  unfold Equivariant multiplyBy
  rw [Preadditive.sum_comp,Functor.map_sum,Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (scalar_equivariant p M over η (b.coord i y)).comp (copy_equivariant i)

def sectionsAt (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : Γ(M,U)) :
    (M ⟶ P) →+ Sections p P U where
  toFun f := onSections p f U x
  map_zero' := by change (0 : M ⟶ P).app U x = 0; rw [Scheme.Modules.Hom.zero_app]; rfl
  map_add' f g := by
    change (f+g).app U x = f.app U x + g.app U x
    rw [Scheme.Modules.Hom.add_app]
    rfl

def copySection : Y →ₗ[k] term p (copies M I) D {o} :=
  ∑ i, (b.coord i).smulRight (onSections p (copyIn M i) (region D {o}) C.τ)

theorem multiplyBy_section (y : Y) :
    onSections p (multiplyBy p M b y) (region D {o}) C.τ = copySection b C y := by
  change sectionsAt p (region D {o}) C.τ (multiplyBy p M b y) = _
  rw [multiplyBy,map_sum,copySection,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change onSections p (copyIn M i) (region D {o})
    (onSections p (scalarMap p M (b.coord i y)) (region D {o}) C.τ) = _
  rw [scalarMap_apply,map_smul]
  rfl

theorem copy_component (i : I) (y : Y) :
    onSections p (copyOut M i) (region D {o}) (copySection b C y) = b.coord i y • C.τ := by
  classical
  rw [copySection,LinearMap.sum_apply,map_sum,Finset.sum_eq_single i]
  · rw [LinearMap.smulRight_apply,map_smul]
    have e : copyIn M i ≫ copyOut M i = 𝟙 M := biproduct.ι_π_self (fun _ : I => M) i
    change _ • onSections p (copyIn M i ≫ copyOut M i) _ _ = _
    rw [e]
    rfl
  · intro j _ ne
    rw [LinearMap.smulRight_apply,map_smul]
    have e : copyIn M j ≫ copyOut M i = 0 := biproduct.ι_π_ne (fun _ : I => M) ne
    change _ • onSections p (copyIn M j ≫ copyOut M i) _ _ = _
    rw [e]
    have z : onSections p (0 : M ⟶ M) (region D {o}) C.τ = 0 :=
      (sectionsAt (P := M) p (region D {o}) C.τ).map_zero
    rw [z,smul_zero]
  · simp

def copyValue (f : Y →ₗ[k] k) : term p (copies M I) D {o} →ₗ[k] k :=
  ∑ i, f (b i) • ((fiber C.toBasisAtZero).comp (onSections p (copyOut M i) (region D {o})))

theorem copy_evaluate (f : Y →ₗ[k] k) (y : Y) : copyValue b C f (copySection b C y) = f y := by
  have e := fiber_scale C.toBasisAtZero 1
  rw [scale,map_one,one_smul,map_one] at e
  have h : ∑ i, b.coord i y • b i = y := b.sum_repr y
  rw [copyValue,LinearMap.sum_apply,← h]
  apply Eq.trans _ (map_sum f _ _).symm
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,LinearMap.comp_apply,copy_component,h,map_smul,e,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_comm]

end
end ACSP.Inversion.ProjectivePair.Cech
