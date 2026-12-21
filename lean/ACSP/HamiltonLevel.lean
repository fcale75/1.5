import ACSP.HamiltonBox
import ACSP.ReflectionLevel

/-! # The adelic level containing the reflection -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

variable [CharZero D]

omit [NumberField F] in
theorem point_inv (B : QuaternionModel F D) (d : I → Fˣ) (i : I) :
    (B.pointAt d i)⁻¹ = B.pointAt d i := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact (Form.point_inverse (B.norm_axis_ne d i) x).trans
    (Form.point_apply (B.norm_axis_ne d i) x).symm

abbrev reflection (B : QuaternionModel F D) (d : I → Fˣ) (i : I) :=
  FiniteIsometries.diagonal B d (B.pointAt d i)

theorem reflection_inv (B : QuaternionModel F D) (d : I → Fˣ) (i : I) :
    (reflection B d i)⁻¹ = reflection B d i := by
  rw [reflection,← map_inv,point_inv]

namespace Choices
variable (S : Choices B d) (i : I) (v : OddPlace F)
local notation "r" => reflection B d i

def level : OpenSubgroup (L).H := ReflectionLevel.level S.box.level (reflection_inv B d i)

theorem compact_level : IsCompact (S.level i : Set (L).H) :=
  ReflectionLevel.compact _ _ S.box.level_compact

theorem reflection_mem : r ∈ S.level i := ReflectionLevel.mem _ _

theorem project : (S.place v).factor.proj r = levi (gramMatrix (Place.signs (FieldAt v) i)) := by
  apply (S.place v).chart.injective
  change (S.place v).chart ((S.place v).chart.symm _) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact ((S.split v).point d (S.scale v.val) i).symm

theorem reflection_odd : (r) v.val ∈ S.localLevel v.val := by
  rw [S.at_odd]
  change (S.place v).factor.proj r ∈ matrices (ringAt v) I
  rw [S.project]
  have h : (ReflectionRoot.turn i : GroupSp I (FieldAt v)) ∈ matrices (ringAt v) I :=
    ReflectionRoot.integral i (ringAt v)
  have e : (ReflectionRoot.turn i : GroupSp I (FieldAt v))^2 =
      levi (gramMatrix (Place.signs (FieldAt v) i)) :=
    Subtype.ext ((ReflectionRoot.square i).trans (sign_matrix i).symm)
  rw [← e]
  exact (matrices (ringAt v) I).pow_mem h 2

theorem project_mem {g : (L).H} (hg : g ∈ S.level i) :
    g v.val ∈ S.localLevel v.val := by
  rcases hg with h | h
  · exact h.1 v.val
  have a := (S.localLevel v.val).mul_mem (S.reflection_odd i v) (h.1 v.val)
  change ((r) * ((r)⁻¹*g)) v.val ∈ S.localLevel v.val at a
  rwa [mul_inv_cancel_left] at a

theorem small_supported {g : (L).H} (hg : g ∈ S.box.level)
    (two : ∀ w : Pl, (2 : 𝓞 F) ∈ w.asIdeal → g w = 1) :
    g ∈ ReflectionLevel.small S.box.level r := by
  refine ⟨hg,?_⟩
  intro w
  change (r) w * g w * ((r) w)⁻¹ ∈ S.localLevel w
  by_cases e : (2 : 𝓞 F) ∈ w.asIdeal
  · rw [two w e,mul_one,mul_inv_cancel]
    exact (S.localLevel w).one_mem
  have h := S.reflection_odd i ⟨w,e⟩
  exact (S.localLevel w).mul_mem ((S.localLevel w).mul_mem h (hg w))
    ((S.localLevel w).inv_mem h)

theorem full (g : ∀ v : OddPlace F, GroupSp I (FieldAt v))
    (hg : ∀ v a b, (g v).val a b ∈ ringAt v) :
    ∃ s : (S.level i).toSubgroup, ∀ v, (S.place v).factor.proj s.val = g v := by
  classical
  let f (w : Pl) : (L).G w := if h : (2 : 𝓞 F) ∉ w.asIdeal then
    (S.place ⟨w,h⟩).chart (g ⟨w,h⟩) else 1
  have fo (x : OddPlace F) : f x.val = (S.place x).chart (g x) := by
    unfold f
    erw [dite_eq_left x.property]
  have ft (w : Pl) (h : (2 : 𝓞 F) ∈ w.asIdeal) : f w = 1 := by
    unfold f
    erw [dite_eq_right (not_not.mpr h)]
  have mem (w : Pl) : f w ∈ S.box.U w := by
    by_cases e : (2 : 𝓞 F) ∈ w.asIdeal
    · rw [ft w e]; exact (S.box.U w).one_mem
    let x : OddPlace F := ⟨w,e⟩
    change f x.val ∈ S.localLevel x.val
    rw [S.at_odd,fo]
    change (S.place x).chart.symm ((S.place x).chart (g x)) ∈ matrices (ringAt x) I
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact hg x
  obtain ⟨s,hs,eq⟩ := S.box.assemble f mem
  have small := S.small_supported i hs (fun w h => (eq w).trans (ft w h))
  refine ⟨⟨s,Or.inl small⟩,fun x => ?_⟩
  change (S.place x).chart.symm (s x.val) = _
  erw [eq,fo,ContinuousMulEquiv.symm_apply_apply]

def product : OddProduct (S.level i) I (FieldAt (F := F)) where
  axis := i
  O := ringAt
  π v := (S.place v).factor.proj
  full := S.full i

theorem reflect : (S.product i).reflection r := by
  refine ⟨S.reflection_mem i,fun w => ?_⟩
  exact (congrArg Subtype.val (S.project i w)).trans (sign_matrix i)

theorem integral (g : (L).H) (hg : g ∈ S.level i) :
    ∀ a b, ((S.product i).π v g).val a b ∈ ringAt v := by
  have h := S.project_mem i v hg
  rw [S.at_odd] at h
  exact h

def theta : Theta.Level (FiniteIsometries.diagonal B d) (S.level i)
    ((S.product i).π v) (S.place v).factor.incl (B.pointAt d i) where
  small := ReflectionLevel.small S.box.level r
  le := ReflectionLevel.le _ _
  reflection := S.reflection_mem i
  cosets _ h := h
  cont := (S.place v).pr
  ct := (S.place v).inc
  right := (S.place v).factor.left
  commute := (S.place v).factor.apart
  integral g hg := by
    let x := (S.place v).factor.incl ((S.place v).factor.proj g)
    have e : x v.val = g v.val :=
      ((L).factor v.val).left _ |>.trans ((S.place v).chart.apply_symm_apply _)
    have a (w : Pl) (ne : w ≠ v.val) : x w = 1 := (L).disjoint ne _
    apply S.small_supported i (g := x)
    · intro w
      by_cases h : w = v.val
      · subst w
        rw [e]
        exact S.project_mem i v hg
      rw [a w h]
      exact (S.box.U w).one_mem
    intro w h
    exact a w (by rintro rfl; exact v.property h)

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
