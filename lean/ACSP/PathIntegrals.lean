import ACSP.SingularContraction
import ACSP.SingularPeriods
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! # Integrating singular one-cocycles on the fundamental groupoid

Split the concatenated path at the middle vertex of a triangle.
A square with two constant edges proves homotopy invariance. -/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {x y z : X}
local notation "Q" => Path.Homotopic.Quotient
open Path.Homotopic.Quotient

theorem integral_homotopic (w : cocycles X k) {p q : Path x y} (h : p.Homotopic q) :
    w.val p.toContinuousMap = w.val q.toContinuousMap := by
  obtain ⟨H⟩ := h
  let s : C(I × I,X) := ⟨fun z => H z,by fun_prop⟩
  have a : (⟨fun t => s (t,0),by fun_prop⟩ : C(I,X)) = ContinuousMap.const I x :=
    ContinuousMap.ext H.source
  have b : (⟨fun t => s (t,1),by fun_prop⟩ : C(I,X)) = ContinuousMap.const I y :=
    ContinuousMap.ext H.target
  have c : (⟨fun t => s (0,t),by fun_prop⟩ : C(I,X)) = p.toContinuousMap :=
    ContinuousMap.ext H.map_zero_left
  have d : (⟨fun t => s (1,t),by fun_prop⟩ : C(I,X)) = q.toContinuousMap :=
    ContinuousMap.ext H.map_one_left
  have eq := square_integral w s
  rwa [a,b,c,d,constant_integral,constant_integral,zero_add,add_zero,eq_comm] at eq

def pathIntegral (w : cocycles X k) (p : Q x y) : k :=
  Quotient.lift (fun a : Path x y => w.val a.toContinuousMap)
    (fun _ _ h => integral_homotopic w h) p

def midpointMap : C(triangle,I) :=
  ⟨fun z => ⟨z.val.1 / 2 + z.val.2,
    add_nonneg (div_nonneg z.property.1 (by norm_num)) z.property.2.1,
    by linarith [z.property.1,z.property.2.2]⟩,by fun_prop⟩

theorem integral_trans (w : cocycles X k) (p : Q x y) (q : Q y z) :
    pathIntegral w (p.trans q) = pathIntegral w p + pathIntegral w q := by
  obtain ⟨u,rfl⟩ := mk_surjective p
  obtain ⟨v,rfl⟩ := mk_surjective q
  let s := (u.trans v).toContinuousMap.comp midpointMap
  have a : s.comp e₀₁ = u.toContinuousMap := by
    ext t
    change (u.trans v) (midpointMap (e₀₁ t)) = u t
    rw [← Path.extend_apply,Path.extend_trans_of_le_half,← Path.extend_apply]
    · congr 1
      change 2 * (t.val / 2 + 0) = t.val
      ring
    change t.val / 2 + 0 ≤ 1/2
    linarith [t.property.2]
  have b : s.comp e₁₂ = v.toContinuousMap := by
    ext t
    change (u.trans v) (midpointMap (e₁₂ t)) = v t
    rw [← Path.extend_apply,Path.extend_trans_of_half_le,← Path.extend_apply]
    · congr 1
      change 2 * ((1-t.val) / 2 + t.val) - 1 = t.val
      ring
    change 1/2 ≤ (1-t.val) / 2 + t.val
    linarith [t.property.1]
  have c : s.comp e₀₂ = (u.trans v).toContinuousMap := by
    ext t
    change (u.trans v) (midpointMap (e₀₂ t)) = (u.trans v) t
    exact congrArg (u.trans v) (Subtype.ext (show 0/2 + t.val = t.val by simp))
  have eq := w.property s
  rw [a,b,c] at eq
  exact eq.symm

theorem integral_reverse (w : cocycles X k) (p : Q x y) :
    pathIntegral w p.symm = -pathIntegral w p := by
  have eq := integral_trans w p p.symm
  rw [trans_symm,show pathIntegral w (refl x) = 0 from constant_integral w x] at eq
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact eq.symm)

end
end ACSP.Picard.Singular
