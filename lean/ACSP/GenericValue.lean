import ACSP.BaireSections
import ACSP.CircleSign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A generic value on a rectangle

If f(g) = h(k) on a comeagre part of a rectangle and each function
takes two values, then f is generically constant on the first open set.
We use this for Borel functions with values in the 2-torsion of the circle.
-/
namespace ACSP.Kernel
open Topology Filter Set ACSP.Category
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem constant_open [BaireSpace X] (f : X → Circle) (m : Measurable f)
    (two : ∀ x, f x + f x = 0) {A : Set X} (o : IsOpen A) (n : A.Nonempty) :
    ∃ a : Circle, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ A ∧
      ∀ᶠ x in residual X, x ∈ U → f x = a := by
  have big : ∃ a : Circle, ¬ IsMeagre (A ∩ {x | f x = a}) := by
    by_contra! bad
    apply not_isMeagre_of_isOpen o n
    refine IsMeagre.mono ?_ ((bad 0).union (bad half))
    intro x hx
    rcases zero_or_half (two x) with h | h
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr ⟨hx,h⟩
  obtain ⟨a,ha⟩ := big
  exact ⟨a,large_open ((measurableSet_singleton a).preimage m).baireMeasurableSet o ha⟩

variable [BaireSpace Y] [BaireSpace (X × Y)]

theorem generic_value (f : X → Circle) (h : Y → Circle)
    (mf : Measurable f) (mh : Measurable h) (two : ∀ y, h y + h y = 0)
    {A : Set X} {B : Set Y} (o : IsOpen A)
    (p : IsOpen B) (l : B.Nonempty)
    (eq : ∀ᶠ z in residual (X × Y), z.1 ∈ A → z.2 ∈ B → f z.1 = h z.2) :
    ∃ a : Circle, ∀ᶠ x in residual X, x ∈ A → f x = a := by
  obtain ⟨a,U,ou,nu,sub,value⟩ := constant_open h mh two p l
  refine ⟨a,?_⟩
  by_contra bad
  have big : ¬ IsMeagre (A ∩ {x | f x ≠ a}) := by
    intro sm
    apply bad
    change ∀ᶠ x in residual X, x ∉ A ∩ {x | f x ≠ a} at sm
    filter_upwards [sm] with x hx hA
    exact not_not.mp fun hn => hx ⟨hA,hn⟩
  obtain ⟨V,ov,nv,sb,ne⟩ := large_open
    ((measurableSet_singleton a).preimage mf).compl.baireMeasurableSet o big
  have v := (tendsto_residual_of_isOpenMap (continuous_fst (Y := Y)) isOpenMap_fst).eventually ne
  have u := (tendsto_residual_of_isOpenMap (continuous_snd (X := X)) isOpenMap_snd).eventually value
  obtain ⟨⟨x,y⟩,⟨xv,yu⟩,e,r,t⟩ := meet_open (ov.prod ou) (nv.prod nu) (eq.and (v.and u))
  exact r xv ((e (sb xv) (sub yu)).trans (t yu))

omit [BaireSpace (X × Y)] in
theorem measurable_generic [SecondCountableTopology Y] [BorelSpace (X × Y)]
    (c : X × Y → Circle) (m : Measurable c) (two : ∀ z, c z + c z = 0)
    {B : Set Y} (p : IsOpen B) (l : B.Nonempty) :
    ∃ t : X → Circle, Measurable t ∧ (∀ x, t x + t x = 0) ∧
      ∀ x a, (∀ᶠ y in residual Y, y ∈ B → c (x,y) = a) → t x = a := by
  classical
  let A := {z | c z = half}
  have k := many_borel (A := A) ((measurableSet_singleton half).preimage m) B p
  let t := (many A B).indicator (fun _ => half)
  have hh : half + half = 0 := by
    unfold half
    rw [← AddCircle.coe_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num,AddCircle.coe_period]
  refine ⟨t,measurable_const.indicator k,fun x => ?_,fun x a h => ?_⟩
  · by_cases hx : x ∈ many A B
    · simp [t,hx,hh]
    simp [t,hx]
  by_cases e : a = half
  · have mem : x ∈ many A B := by
      intro small
      change ∀ᶠ y in residual Y, y ∉ B ∩ {y | (x,y) ∈ A} at small
      obtain ⟨y,hy,v,w⟩ := meet_open p l (h.and small)
      exact w ⟨hy,(v hy).trans e⟩
    exact (indicator_of_mem mem _).trans e.symm
  have out : x ∉ many A B := by
    intro big
    apply big
    change ∀ᶠ y in residual Y, y ∉ B ∩ {y | (x,y) ∈ A}
    filter_upwards [h] with y hy u
    exact e ((hy u.1).symm.trans u.2)
  obtain ⟨y,hy,r⟩ := meet_open p l h
  have u := two (x,y)
  rw [r hy] at u
  exact (indicator_of_notMem out _).trans ((zero_or_half u).resolve_right e).symm

end
end ACSP.Kernel
