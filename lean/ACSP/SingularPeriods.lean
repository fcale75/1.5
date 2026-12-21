import ACSP.SingularPullback
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Detecting ordinary H¹ by paths, component by component -/
namespace ACSP.Picard.Singular
open scoped unitInterval TensorProduct
noncomputable section

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]

def anchor (y : Y) := Classical.choose (pathComponent.nonempty y)

theorem anchor_joined (y : Y) : Joined y (anchor y) :=
  Classical.choose_spec (pathComponent.nonempty y)

def spoke (y : Y) : C(I,Y) := (anchor_joined y).symm.somePath.toContinuousMap

theorem same_anchor (p : C(I,Y)) : anchor (p 0) = anchor (p 1) := by
  have h : Joined (p 0) (p 1) := ⟨⟨p,rfl,rfl⟩⟩
  have e := pathComponent_congr h
  unfold anchor
  exact congrArg (fun s : {s : Set Y // s.Nonempty} => Classical.choose s.property)
    (show (⟨_,pathComponent.nonempty (p 0)⟩ : {s : Set Y // s.Nonempty}) =
      ⟨_,pathComponent.nonempty (p 1)⟩ from Subtype.ext e.symm)

variable (k : Type) [Field k]

def evaluatePath (p : C(I,Y)) : cocycles Y k →ₗ[k] k where
  toFun w := w.val p - (w.val (spoke (p 1)) - w.val (spoke (p 0)))
  map_add' u v := by simp only [Submodule.coe_add,Pi.add_apply]; abel
  map_smul' r u := by simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_sub]; rfl

def period (p : C(I,Y)) : H1 Y k →ₗ[k] k :=
  (boundary Y k).range.liftQ (evaluatePath k p) (by
    rintro _ ⟨v,rfl⟩
    have src (y : Y) : spoke y 0 = anchor y := (anchor_joined y).symm.somePath.source
    have tgt (y : Y) : spoke y 1 = y := (anchor_joined y).symm.somePath.target
    change v (p 1) - v (p 0) -
      ((v (spoke (p 1) 1) - v (spoke (p 1) 0)) -
       (v (spoke (p 0) 1) - v (spoke (p 0) 0))) = 0
    rw [src,src,tgt,tgt,same_anchor p]
    abel)

theorem periods_detect (x : H1 Y k) (h : ∀ p : C(I,Y), period k p x = 0) :
    x = 0 := by
  obtain ⟨w,rfl⟩ := (boundary Y k).range.mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨fun y => w.val (spoke y),Subtype.ext ?_⟩
  funext p
  exact (sub_eq_zero.mp (show w.val p - (w.val (spoke (p 1)) -
    w.val (spoke (p 0))) = 0 from h p)).symm

variable (F : Type) [Field F] [Algebra F k]

def extendClass (Y : Type) [TopologicalSpace Y] : H1 Y F →ₗ[F] H1 Y k :=
  let m : cocycles Y F →ₗ[F] cocycles Y k := {
    toFun w := ⟨fun p => algebraMap F k (w.val p),fun s => by rw [← map_add,w.property]⟩
    map_add' u v := Subtype.ext (funext fun p => map_add (algebraMap F k) (u.val p) (v.val p))
    map_smul' r u := Subtype.ext (funext fun p => by
      change algebraMap F k (r * u.val p) = r • algebraMap F k (u.val p)
      rw [map_mul,Algebra.smul_def]) }
  (boundary Y F).range.liftQ (((boundary Y k).range.mkQ.restrictScalars F).comp m) (by
    rintro _ ⟨v,rfl⟩
    change (boundary Y k).range.mkQ (m (boundary Y F v)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨fun y => algebraMap F k (v y),Subtype.ext (funext fun p =>
      (map_sub (algebraMap F k) (v (p 1)) (v (p 0))).symm)⟩)

theorem extend_period (p : C(I,Y)) (x : H1 Y F) :
    period k p (extendClass k F Y x) = algebraMap F k (period F p x) := by
  obtain ⟨w,rfl⟩ := (boundary Y F).range.mkQ_surjective x
  change algebraMap F k (w.val p) - (algebraMap F k (w.val (spoke (p 1))) -
    algebraMap F k (w.val (spoke (p 0)))) =
    algebraMap F k (w.val p - (w.val (spoke (p 1)) - w.val (spoke (p 0))))
  simp only [map_sub]

theorem extend_pull (f : C(X,Y)) (x : H1 Y F) :
    extendClass k F X (pullback f F x) = pullback f k (extendClass k F Y x) := by
  obtain ⟨w,rfl⟩ := (boundary Y F).range.mkQ_surjective x
  rfl

end
end ACSP.Picard.Singular
