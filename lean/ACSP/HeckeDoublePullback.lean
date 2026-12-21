import ACSP.HeckeConvolutionAction
import ACSP.HeckeDoubleCoordinates
import ACSP.SimilitudeOrders

/-! # A double coset acts with multiplicity one on each constituent coset -/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (q : ℕ)
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q
local notation "M" => ((G) ⧸ K) →₀ k
local notation "H" => hecke (K) k
local notation "δ" => origin t I k q


local notation "F" => HeckeFunction (K) k


local notation "D" => DoubleCoset.Quotient ((K) : Set (G)) (K)

def doubleOperator (c : D) : F :=
  (HeckeFunction.double_bijective (k := k) (full_open q)
    (isCompact_iff_compactSpace.mpr (full_compact q))).surjective
      (Finsupp.single c 1) |>.choose

theorem double_weights (c : D) (x : (G) ⧸ K) [Decidable (HeckeFunction.classOf (K) x = c)] :
    (doubleOperator (k := k) q c).weights x =
      if HeckeFunction.classOf (K) x = c then 1 else 0 := by
  classical
  have e : (doubleOperator (k := k) q c).doubleWeights = Finsupp.single c 1 :=
    ((HeckeFunction.double_bijective (k := k) (full_open q)
      (isCompact_iff_compactSpace.mpr (full_compact q))).surjective
        (Finsupp.single c 1)).choose_spec
  rw [← HeckeFunction.doubleValue_class]
  change (doubleOperator (k := k) q c).doubleWeights (HeckeFunction.classOf (K) x) = _
  rw [e,Finsupp.single_apply]
  simp only [eq_comm (a := c)]

theorem double_support (c : D) (x : (G) ⧸ K) :
    x ∈ (doubleOperator (k := k) q c).weights.support ↔ HeckeFunction.classOf (K) x = c := by
  classical
  rw [Finsupp.mem_support_iff,double_weights]
  split <;> simp_all

theorem pull_double (c : D) :
    ∀ᶠ n in atTop, ∃ e : q ≤ n,
      ∃ h : ∀ i : (doubleOperator (k := k) q c).weights.support, Admits n q i.val.out,
        ∀ x, S.res q n e (d.convolutionAction q (doubleOperator q c) x) =
          ∑ i : (doubleOperator (k := k) q c).weights.support, S.pull (h i) x := by
  classical
  filter_upwards [d.pull_convolution q (doubleOperator q c)] with n hn
  obtain ⟨e,h,f⟩ := hn
  refine ⟨e,h,fun x => (f x).trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [double_weights,ite_eq_left ((double_support (k := k) q c i.val).mp i.property),one_smul]

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
