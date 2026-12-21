import ACSP.SmoothCenter

/-! # Specializing an integral action of the smooth center

Given R → k, regard a smooth k-representation as a smooth R-module.
Naturality for the endomorphism given by multiplication by any element
of k ensures that the induced operators are k-linear. -/
namespace ACSP.Picard
noncomputable section
variable {G R k Z X Y : Type} [Group G] [TopologicalSpace G] [CommRing R] [Field k]
    [CommRing Z] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

def RingSmooth {V : Type} [AddCommGroup V] [Module R V] (ρ : G →* V ≃ₗ[R] V) : Prop :=
  ∀ x, IsLocallyConstant (fun g => ρ g x)

structure IntegralSmoothCenter (G R Z : Type) [Group G] [TopologicalSpace G]
    [CommRing R] [CommRing Z] where
  act : ∀ {V : Type} [AddCommGroup V] [Module R V] (ρ : G →* V ≃ₗ[R] V),
    RingSmooth ρ → Z →+* Module.End R V
  commutes : ∀ {V : Type} [AddCommGroup V] [Module R V] (ρ : G →* V ≃ₗ[R] V)
    (sm : RingSmooth ρ) (z : Z) g x, ρ g (act ρ sm z x) = act ρ sm z (ρ g x)
  natural : ∀ {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : G →* V ≃ₗ[R] V) (σ : G →* W ≃ₗ[R] W) (sm : RingSmooth ρ) (sn : RingSmooth σ)
    (f : V →ₗ[R] W), (∀ g x, f (ρ g x) = σ g (f x)) →
      ∀ z x, f (act ρ sm z x) = act σ sn z (f x)

namespace IntegralSmoothCenter
variable (C : IntegralSmoothCenter G R Z) (ι : R →+* k)

def overRing (ρ : G →* X ≃ₗ[k] X) :
    letI : Module R X := Module.compHom X ι
    G →* X ≃ₗ[R] X := by
  letI : Module R X := Module.compHom X ι
  exact
    { toFun := fun g =>
        { (ρ g).toAddEquiv with
          map_smul' := fun c x => map_smul (ρ g) (ι c) x }
      map_one' := LinearEquiv.ext fun x => show ρ 1 x = x by rw [map_one]; rfl
      map_mul' := fun g h => LinearEquiv.ext fun x =>
        show ρ (g*h) x = ρ g (ρ h x) by rw [map_mul]; rfl }

def overMap (f : X →ₗ[k] Y) :
    letI : Module R X := Module.compHom X ι
    letI : Module R Y := Module.compHom Y ι
    X →ₗ[R] Y := by
  letI : Module R X := Module.compHom X ι
  letI : Module R Y := Module.compHom Y ι
  exact { f.toAddMonoidHom with map_smul' := fun c x => map_smul f (ι c) x }

def fieldAction (ρ : G →* X ≃ₗ[k] X) (sm : Smooth ρ) : Z →+* Module.End k X := by
  letI : Module R X := Module.compHom X ι
  let τ := overRing ι ρ
  have st : RingSmooth τ := sm
  let A := C.act τ st
  have lin (z : Z) (c : k) (x : X) : A z (c • x) = c • A z x := by
    let f := c • (LinearMap.id : X →ₗ[k] X)
    exact (C.natural τ τ st st (overMap ι f)
      (fun g y => (map_smul (ρ g) c y).symm) z x).symm
  exact
    { toFun := fun z => { (A z).toAddMonoidHom with map_smul' := lin z }
      map_zero' := LinearMap.ext fun x =>
        show A 0 x = 0 by rw [map_zero]; rfl
      map_one' := LinearMap.ext fun x =>
        show A 1 x = x by rw [map_one]; rfl
      map_add' := fun z w => LinearMap.ext fun x =>
        show A (z+w) x = A z x + A w x by rw [map_add]; rfl
      map_mul' := fun z w => LinearMap.ext fun x =>
        show A (z*w) x = A z (A w x) by rw [map_mul]; rfl }

def specialize : SmoothCenter G k Z where
  act := fun ρ sm => C.fieldAction ι ρ sm
  commutes := by
    intro V _ _ ρ sm z g x
    let _ : Module R V := Module.compHom V ι
    exact C.commutes (overRing ι ρ) sm z g x
  natural := by
    intro V W _ _ _ _ ρ σ sm sn f hf z x
    let _ : Module R V := Module.compHom V ι
    let _ : Module R W := Module.compHom W ι
    exact C.natural (overRing ι ρ) (overRing ι σ) sm sn (overMap ι f) hf z x

end IntegralSmoothCenter
end
end ACSP.Picard
