import ACSP.TorusCenterValue
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! # Compatible group algebras of the discrete quotients of a torus

Elements may have infinite support on the torus. Every projection to
the group algebra of a discrete quotient has finite support. -/
namespace ACSP.Picard.TorusAlgebra
open CosetInduction
noncomputable section
variable {T k V W : Type} [CommGroup T] [TopologicalSpace T]
    [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {J K : OpenSubgroup T}
local notation "Q" J:max => T ⧸ OpenSubgroup.toSubgroup J
local notation "A" J:max => MonoidAlgebra k (T ⧸ OpenSubgroup.toSubgroup J)

def project (k : Type) [Field k] (h : J ≤ K) : MonoidAlgebra k (Q J) →+* MonoidAlgebra k (Q K) :=
  MonoidAlgebra.mapDomainRingHom k (QuotientGroup.map J.toSubgroup K.toSubgroup
    (MonoidHom.id T) h)

theorem project_single (h : J ≤ K) (g : T) (c : k) :
    project k h (MonoidAlgebra.single (QuotientGroup.mk g) c) =
      MonoidAlgebra.single (QuotientGroup.mk g) c := by
  change MonoidAlgebra.mapDomain _ _ = _
  rw [MonoidAlgebra.mapDomain_single]
  rfl

def limitRing (T k : Type) [CommGroup T] [TopologicalSpace T] [Field k] :
    Subring (∀ J : OpenSubgroup T, MonoidAlgebra k (T ⧸ J.toSubgroup)) where
  carrier := {a | ∀ {J K : OpenSubgroup T} (h : J ≤ K), project k h (a J) = a K}
  zero_mem' := fun {_ _} h => map_zero (project k h)
  one_mem' := fun {_ _} h => map_one (project k h)
  add_mem' := by
    intro a b ha hb J K h
    rw [Pi.add_apply,Pi.add_apply,map_add,ha h,hb h]
  neg_mem' := by
    intro a ha J K h
    rw [Pi.neg_apply,Pi.neg_apply,map_neg,ha h]
  mul_mem' := by
    intro a b ha hb J K h
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,ha h,hb h]

theorem compatible (z : limitRing T k) (h : J ≤ K) : project k h (z.val J) = z.val K :=
  z.property h

def atLevel (J : OpenSubgroup T) : limitRing T k →+* A J where
  toFun z := z.val J
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (ρ : T →* V ≃ₗ[k] V) {x : V}

def applyAt (J : OpenSubgroup T) (hx : ∀ g ∈ J, ρ g x = x) (a : A J) : V :=
  evaluate (K := J.toSubgroup) ρ hx a.coeff

theorem apply_single (hx : ∀ g ∈ J, ρ g x = x) (g : T) (c : k) :
    applyAt ρ J hx (MonoidAlgebra.single (QuotientGroup.mk g) c) = c • ρ g x :=
  evaluate_point ρ (K := J.toSubgroup) hx g c

theorem apply_add (hx : ∀ g ∈ J, ρ g x = x) (a b : A J) :
    applyAt ρ J hx (a+b) = applyAt ρ J hx a + applyAt ρ J hx b :=
  map_add (evaluate (K := J.toSubgroup) ρ hx) _ _

theorem apply_zero (hx : ∀ g ∈ J, ρ g x = x) :
    applyAt ρ J hx 0 = 0 := map_zero (evaluate (K := J.toSubgroup) ρ hx)

theorem apply_refine (h : J ≤ K) (hx : ∀ g ∈ K, ρ g x = x) (a : A J) :
    applyAt ρ K hx (project k h a) = applyAt ρ J (fun g hg => hx g (h hg)) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,apply_zero,apply_zero]
  | add a b ha hb => rw [map_add,apply_add,apply_add,ha,hb]
  | single q c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    rw [project_single,apply_single,apply_single]

def stabilizes (sm : Smooth ρ) (v : V) : OpenSubgroup T where
  carrier := {g | ρ g v = v}
  one_mem' := by change ρ 1 v = v; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh
    change ρ (g*h) v = v
    rw [map_mul,LinearEquiv.mul_apply,show ρ h v = v from hh]
    exact hg
  inv_mem' := by
    intro g hg
    change ρ g⁻¹ v = v
    apply (ρ g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,show ρ g v = v from hg]
    rfl
  isOpen' := (sm v).isOpen_fiber v

def act (sm : Smooth ρ) (z : limitRing T k) (v : V) : V :=
  applyAt ρ (stabilizes ρ sm v) (x := v) (fun _ h => h) (z.val _)

theorem act_at (sm : Smooth ρ) (z : limitRing T k) (hx : ∀ g ∈ J, ρ g x = x) :
    act ρ sm z x = applyAt ρ J hx (z.val J) := by
  let h : J ≤ stabilizes ρ sm x := fun _ hg => hx _ hg
  unfold act
  rw [← compatible z h]
  exact apply_refine ρ h (fun _ h => h) _

end
end ACSP.Picard.TorusAlgebra
