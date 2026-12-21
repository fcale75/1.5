import ACSP.ClassHeckeModTwo

/-! # An exact criterion on the class set at an odd division place

For ordinary Hecke operators away from p and the division place, the
conclusion for every function killed by all Hecke squares is equivalent
to a bound on simple quotients of the spans of translates of zero
eigenvectors. All functions and representations are in characteristic two. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain ClassSet DoubleCoset Weil OddDivision Picard
open Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} (N : Norms (F := F) L)
    (Γ : Subgroup L.H) {V : OpenSubgroup L.H}
    (p : HeightOneSpectrum (𝓞 F))
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    (k : Type) [Field k] (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
local notation "Y" => Classes Γ V.toSubgroup → k
local notation "π" => localAction Γ k div.normalizes


variable [CharP k 2] [IsAlgClosed k] [Finite (Classes Γ V.toSubgroup)]
    [IsUltrametricDist D] [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (B : QuaternionModel (r.v.adicCompletion F) D)
    {l : ℕ} (odd : Odd l) (small : ‖(l:D)‖ < 1)
local notation "T" => goodOperator N Γ p k cv r.v

include odd small in
theorem large_class_quotient {x : Y} (sq : ∀ q, T q (T q x) = 0)
    {d : Dˣ} (hd : d ∈ principalUnits D) (one : B.normUnits d = 1) (move : π d x ≠ x) :
    ∃ y : Y, (∀ q, T q y = 0) ∧ ∃ S : SimpleQuotient π y,
      2 < Module.finrank k (cyclic π y ⧸ S.N) ∧
      S.σ d (S.N.mkQ (generator π y)) ≠ S.N.mkQ (generator π y) :=
  large_zero_quotient T B π (goodOperator_commute N Γ p k cv r.v)
    (goodOperator_action N Γ p k cv div) (smooth_class_action Γ k div) odd small sq hd one move

include odd small in
theorem class_zero_criterion [ProperSpace D] (norm : ∀ x, ‖x‖ = B.absolute x) :
    smallZeroQuotients T π ↔
      ∀ x : Y, (∀ q, T q (T q x) = 0) →
        ∀ d ∈ principalUnits D, B.normUnits d = 1 → ∀ z : L.H,
          x (DoubleCoset.mk Γ V.toSubgroup (z*r.factor.incl d)) =
            x (DoubleCoset.mk Γ V.toSubgroup z) := by
  rw [zero_quotient_criterion B norm T π (goodOperator_commute N Γ p k cv r.v)
    (goodOperator_action N Γ p k cv div) (smooth_class_action Γ k div) odd small]
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun d =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h z
    rw [← translate_apply (div.normalizes d) x]
    exact congrFun h _
  intro h
  funext c
  change x (DoubleCoset.mk Γ V.toSubgroup (c.out*r.factor.incl d)) = x c
  rw [h,out_eq']

end
end ACSP.LocalGroups
