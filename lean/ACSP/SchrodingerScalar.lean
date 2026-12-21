import ACSP.SchwartzSpace
import ACSP.Projection
import Mathlib.Topology.Constructions.SumProd

/-!
# The commutant of translation and multiplication by characters

Regard the graph of an intertwiner as functions on two copies of X.
Multipliers separate a point of the second copy from the support of
a function on the first whenever that function vanishes at the point.
This proves that the intertwiner acts pointwise. Translations make
the resulting scalar constant.
-/
namespace ACSP.Weil.Schwartz
open Projection
noncomputable section
variable {X k : Type} [TopologicalSpace X] [Field k]

def pair (T : Schwartz k X →ₗ[k] Schwartz k X) :
    Schwartz k X →ₗ[k] ((Bool × X) → k) where
  toFun f z := if z.1 then (T f).val z.2 else f.val z.2
  map_add' f g := by funext z; split <;> simp_all
  map_smul' a f := by funext z; split <;> simp_all

def Multipliers (T : Schwartz k X →ₗ[k] Schwartz k X) : Prop :=
  ∀ x y : X, x ≠ y → ∃ (m : X → k) (d : Schwartz k X →ₗ[k] Schwartz k X),
    IsLocallyConstant m ∧ m x ≠ m y ∧ (∀ f, (d f).val = m * f.val) ∧
    ∀ f, T (d f) = d (T f)

theorem Multipliers.at_zero {T : Schwartz k X →ₗ[k] Schwartz k X}
    (h : Multipliers T) {x : X} (f : Schwartz k X) (zero : f.val x = 0) :
    (T f).val x = 0 := by
  let B := (fun y : X => (false,y)) '' Function.support f.val
  have cp : IsCompact B := f.property.2.image (continuous_const.prodMk continuous_id)
  have sep : ∀ a ∈ ({(true,x)} : Set (Bool × X)), ∀ b ∈ B,
      ∃ m, Acts (pair T).range m ∧ m a ≠ m b := by
    rintro _ rfl _ ⟨y,hy,rfl⟩
    obtain ⟨m,d,lc,ne,v,e⟩ := h x y (fun eq => hy (eq ▸ zero))
    refine ⟨m ∘ Prod.snd,⟨lc.comp_continuous continuous_snd,?_⟩,ne⟩
    rintro _ ⟨w,rfl⟩
    refine ⟨d w,?_⟩
    funext z
    rcases z with ⟨a,z⟩
    cases a <;> simp [pair,e,v]
  obtain ⟨m,a,u,v⟩ := separate isCompact_singleton cp sep
  obtain ⟨w,hw⟩ := a.2 _ ((pair T).mem_range_self f)
  have eq : w = 0 := by
    apply Subtype.ext
    funext y
    have val : w.val y = m (false,y) * f.val y := congrFun hw (false,y)
    by_cases z : f.val y = 0
    · rw [val,z,mul_zero]; rfl
    rw [val,v _ ⟨y,z,rfl⟩,zero_mul]
    rfl
  have val : (T w).val x = m (true,x) * (T f).val x := congrFun hw (true,x)
  simpa only [eq,map_zero,u _ (Set.mem_singleton _),one_mul,Submodule.coe_zero,Pi.zero_apply]
    using val.symm

theorem scalar [AddCommGroup X] (T : Schwartz k X →ₗ[k] Schwartz k X)
    (h : Multipliers T) (trans : ∀ x : X, ∃ d : Schwartz k X →ₗ[k] Schwartz k X,
      (∀ f, (d f).val 0 = f.val x) ∧ ∀ f, T (d f) = d (T f))
    (φ : Schwartz k X) (one : φ.val 0 = 1) :
    ∃ a : k, ∀ f, T f = a • f := by
  have origin (f : Schwartz k X) : (T f).val 0 = (T φ).val 0 * f.val 0 := by
    have eq := h.at_zero (x := 0) (f - f.val 0 • φ) (by simp [one])
    simpa [sub_eq_zero,mul_comm] using eq
  refine ⟨(T φ).val 0,fun f => ?_⟩
  apply Subtype.ext
  funext x
  obtain ⟨d,v,e⟩ := trans x
  have eq := origin (d f)
  rw [e,v,v] at eq
  exact eq

end
end ACSP.Weil.Schwartz
