import ACSP.Frequency
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Smooth characters of the additive group of a local field

On the compact ring of integers, distinct characters are linearly
independent. Assigning a value to every character therefore defines a
linear functional on their span. If the assignment respects products,
a finite cover argument realizes it by evaluation at one point.
-/
namespace ACSP.Duality
open Module

variable {P k T X : Type*} [Field k] [Group T] [TopologicalSpace X]

theorem interpolation (e : P → T →* k) (v : P → k) (compat : Function.FactorsThrough v e) :
    ∃ l : (T → k) →ₗ[k] k, ∀ z, l (e z) = v z := by
  classical
  let b := Basis.span (linearIndependent_monoidHom T k)
  let w := Function.extend e v (fun _ => 0)
  obtain ⟨l,hl⟩ := (b.constr k w).exists_extend
  refine ⟨l,fun z => ?_⟩
  have h := DFunLike.congr_fun hl (b (e z))
  rw [Basis.constr_basis] at h
  rw [LinearMap.comp_apply] at h
  have r : (b (e z)).val = (e z : T → k) := by simp [b,Basis.span_apply]
  exact (congrArg l r.symm).trans (h.trans (compat.extend_apply _ z))

omit [Group T] in
theorem evaluation [AddZeroClass P] [CompactSpace X]
    (j : X → T) (onto : Function.Surjective j) (e : P → T → k) (v : P → k)
    (lc : ∀ z, IsLocallyConstant (e z ∘ j))
    (eadd : ∀ z w, e (z+w) = e z * e w)
    (vadd : ∀ z w, v (z+w) = v z * v w) (nz : v 0 ≠ 0)
    (l : (T → k) →ₗ[k] k) (hl : ∀ z, l (e z) = v z) :
    ∃ x : X, ∀ z, e z (j x) = v z := by
  by_contra! bad
  let good := fun f : T → k => ∀ z, l (e z * f) = v z
  have cut : ∃ f : T → k, (∀ x ∈ (Set.univ : Set X), f (j x) = 0) ∧
      ∀ h, good h → good (f*h) := by
    refine isCompact_univ.induction_on ⟨1,by simp,by simp⟩ ?_ ?_ ?_
    · rintro s t sub ⟨f,zero,act⟩
      exact ⟨f,fun x hx => zero x (sub hx),act⟩
    · rintro s t ⟨f,zero,act⟩ ⟨g,zero',act'⟩
      refine ⟨f*g,?_,fun h hh => by rw [mul_assoc]; exact act _ (act' h hh)⟩
      rintro x (hx|hx)
      · simp [zero x hx]
      · simp [zero' x hx]
    · intro x _
      obtain ⟨a,ne⟩ := bad x
      let d := e a (j x)
      let c := (v a - d)⁻¹
      let f := c • (e a - d • (1 : T → k))
      refine ⟨{y | (e a ∘ j) y = d},mem_nhdsWithin_of_mem_nhds
        (((lc a).isOpen_fiber d).mem_nhds rfl),f,?_,?_⟩
      · intro y (hy : e a (j y) = d)
        simp [f,hy]
      · intro h hh z
        have id : e z * (f * h) = c • (e (z+a)*h - d • (e z*h)) := by
          rw [eadd]
          ext y
          simp only [f,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul]
          ring
        rw [id,map_smul,map_sub,map_smul,hh,hh,vadd,smul_eq_mul,smul_eq_mul,
          mul_comm (v z),← sub_mul,← mul_assoc,show c * (v a - d) = 1 from
            inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ne)),one_mul]
  obtain ⟨f,hf,act⟩ := cut
  have h := act 1 (fun z => by rw [mul_one,hl]) 0
  have zero : f = 0 := by
    ext t
    obtain ⟨x,rfl⟩ := onto t
    exact hf x (Set.mem_univ _)
  exact nz (h.symm.trans (by rw [zero,zero_mul,mul_zero,map_zero]))

variable [Field P] [TopologicalSpace P] [IsTopologicalRing P]

omit [TopologicalSpace P] [IsTopologicalRing P] in
theorem zero {ψ : P → kˣ} (add : ∀ z w, ψ (z+w) = ψ z * ψ w) : ψ 0 = 1 := by
  have h := add 0 0
  rw [zero_add] at h
  exact (mul_left_cancel ((mul_one (ψ 0)).trans h)).symm

/-- For a character trivial on O, the parameter belongs to O.
The conductor condition means O is its own annihilator for ψ. -/
theorem integral (O : Subring P) [CompactSpace O] (ψ χ : P → kˣ)
    (smooth : IsLocallyConstant ψ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (plus : ∀ a b, χ (a+b) = χ a * χ b)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    (trivial : ∀ z ∈ O, χ z = 1) : ∃ u : O, ∀ z, ψ (z * u.val) = χ z := by
  let e : P → Multiplicative O →* k := fun z => {
    toFun := fun a => (ψ (z * a.toAdd.val) : k)
    map_one' := by
      change (ψ (z * (0 : O).val) : k) = 1
      rw [Subring.coe_zero,mul_zero,zero add,Units.val_one]
    map_mul' := by
      intro a b
      change (ψ (z * (a.toAdd + b.toAdd).val) : k) = _
      rw [Subring.coe_add,mul_add,add,Units.val_mul]
  }
  let v := fun z => (χ z : k)
  have compat : Function.FactorsThrough v e := by
    intro z w eq
    have mem : z-w ∈ O := by
      apply conductor
      intro u
      have h : ψ (z * u.val) = ψ (w * u.val) :=
        Units.ext (DFunLike.congr_fun eq (Multiplicative.ofAdd u))
      apply mul_right_cancel (b := ψ (w * u.val))
      rw [← add,sub_mul,sub_add_cancel,h,one_mul]
    have ht := plus (z-w) w
    rw [sub_add_cancel,trivial _ mem,one_mul] at ht
    exact congrArg Units.val ht
  obtain ⟨l,hl⟩ := interpolation e v compat
  have lc (z : P) : IsLocallyConstant ((e z : Multiplicative O → k) ∘ Multiplicative.ofAdd) :=
    (smooth.comp_continuous (continuous_const.mul continuous_subtype_val :
      Continuous (fun u : O => z * u.val))).comp Units.val
  have mul (z w : P) :
      (e (z+w) : Multiplicative O → k) = (e z : Multiplicative O → k) * e w := by
    ext a
    change (ψ ((z+w) * a.toAdd.val) : k) = _
    rw [add_mul,add,Units.val_mul]
    rfl
  obtain ⟨u,hu⟩ := evaluation Multiplicative.ofAdd Multiplicative.ofAdd.surjective
    (fun z => (e z : Multiplicative O → k)) v lc mul
    (fun z w => by simp [v,plus]) (χ 0).ne_zero l hl
  exact ⟨u,fun z => Units.ext (hu z)⟩

open Filter Topology

theorem represent (O : Subring P) [CompactSpace O] (ψ χ : P → kˣ)
    (smooth : IsLocallyConstant ψ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (lc : IsLocallyConstant χ) (plus : ∀ a b, χ (a+b) = χ a * χ b)
    (conductor : ∀ z, (∀ u : O, ψ (z * u.val) = 1) → z ∈ O)
    {t : P} (ht : t ≠ 0) (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) :
    ∃ a : P, ∀ z, χ z = ψ (a*z) := by
  let f := fun p : P × O => χ (p.1 * p.2.val)
  have cf : IsLocallyConstant f := lc.comp_continuous
    (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  have sub : ({0} : Set P) ×ˢ (Set.univ : Set O) ⊆ {p | f p = 1} := by
    rintro ⟨x,y⟩ ⟨(rfl : x = 0),_⟩
    simp [f,zero plus]
  obtain ⟨U,W,op,_,z,all,inside⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (cf.isOpen_fiber 1) sub
  obtain ⟨n,hn⟩ := (lim.eventually (op.eventually_mem (z (Set.mem_singleton 0)))).exists
  have trivial (y : P) (hy : y ∈ O) : χ (t^n*y) = 1 :=
    inside (show (t^n,(⟨y,hy⟩ : O)) ∈ U ×ˢ W from ⟨hn,all (Set.mem_univ _)⟩)
  obtain ⟨u,hu⟩ := integral O ψ (fun y => χ (t^n*y)) smooth add
    (fun a b => by rw [mul_add,plus]) conductor trivial
  refine ⟨u.val/t^n,fun y => ?_⟩
  have e := hu (y / t^n)
  rw [mul_div_cancel₀ _ (pow_ne_zero _ ht)] at e
  exact e.symm.trans (congrArg ψ (by ring))

end ACSP.Duality
