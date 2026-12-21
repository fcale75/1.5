import ACSP.SignedPeriod

/-!
# Passing the local invariances to the closed subgroup they generate

Away from the places supporting the operators, invariance of
both spaces passes to every translated product. At the prescribed
places the next principal subgroup acts trivially up to sign.
-/
namespace ACSP.Balls
open Matrix Picard Sp.Line ClassSet
noncomputable section

variable {T k K J : Type} [Field k] [Group T] [Group K]
    {W Z : Submodule k (T → k)} {R : Subgroup T} {A : W →ₗ[k] T → k}

theorem operators_fixed (op : A ∈ operators R W)
    {u : T} (comm : ∀ s ∈ R, Commute u s)
    (fix : ∀ w ∈ W, u ∈ periods w) (w : W) : u ∈ periods (A w) := by
  intro x
  induction op using Submodule.span_induction with
  | mem A h =>
    obtain ⟨s,rfl⟩ := h
    change w.val (x*u*s.val) = w.val (x*s.val)
    rw [mul_assoc,(comm _ s.property).eq,← mul_assoc]
    exact fix _ w.property _
  | zero => rfl
  | add _ _ _ _ a b => simp only [LinearMap.add_apply,Pi.add_apply,a,b]
  | smul _ _ _ a => simp only [LinearMap.smul_apply,Pi.smul_apply,a]

variable [TopologicalSpace T] {Δ : Subgroup T} {j : K →* T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k}

theorem Prescribed.away (h : Prescribed j Δ R v m W Z z)
    {u : T} (comm : ∀ s ∈ R, Commute u s)
    (fw : ∀ w ∈ W, u ∈ periods w) (fz : ∀ w ∈ Z, u ∈ periods w) :
    u ∈ periods z := by
  obtain ⟨_,_,_,_,d,A,B,oa,ob,rfl⟩ := h
  intro x
  have eq : valueAt A (x*u) = valueAt A x :=
    LinearMap.ext fun w => operators_fixed oa comm fw w x
  unfold product
  rw [eq]
  exact operators_fixed ob comm fz _ _

/-- The three types of local factors at the limiting compact level.
The first includes all signs, the second the full units away from
the operators, and the third the scalar multiples of principal
matrices at the prescribed places. -/
def factors (j : K →* T) (R : Subgroup T) (v : J → OddPlace T k Δ) (m : J → ℕ)
    (W Z : Submodule k (T → k)) : Set T :=
  {u | u ∈ j.range ∨
    ((∀ s ∈ R, Commute u s) ∧ (∀ w ∈ W, u ∈ periods w) ∧ (∀ w ∈ Z, u ∈ periods w)) ∨
    ∃ l, ∃ g : SL (v l).P, ∃ c : (v l).P, ∃ X, u = (v l).i g ∧
      g.val = c • entry ((v l).depth (m l) * (⟨_,(v l).int⟩ : (v l).O)) X}

variable [IsTopologicalGroup T]

theorem Prescribed.invariance (h : Prescribed j Δ R v m W Z z) (compact : CompactClasses Δ)
    (units : ∀ l x, (v l).red x ≠ 0 → IsUnit x)
    (zero : ∀ l, (v l).red ⟨_,(v l).int⟩ = 0) (odd : ∀ l, (2:(v l).F) ≠ 0)
    (sign : ∀ l, (v l).i (minusId _) ∈ j.range) :
    (Subgroup.closure (factors j R v m W Z)).topologicalClosure ≤ periods z := by
  apply Subgroup.topologicalClosure_minimal _ _
    ((periods z).isClosed_of_isOpen (compact.open_periods h.1.1 h.1.2))
  apply (Subgroup.closure_le _).mpr
  rintro u (r|⟨comm,fw,fz⟩|⟨l,g,c,X,rfl,eq⟩)
  · exact h.fixed r
  · exact h.away comm fw fz
  exact h.signed l (units l) (zero l) (odd l) (sign l) g c X eq

end
end ACSP.Balls
