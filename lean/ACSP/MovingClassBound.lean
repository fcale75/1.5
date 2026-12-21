import ACSP.FixedJointClass

/-! # The dimension bound in the ordinary zero eigenspace at an odd division place

The Galois input concerns cuspidal constituents in characteristic zero.
The conclusion concerns simple quotients in characteristic two. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain ClassSet DoubleCoset Weil OddDivision Picard
open Hecke FiniteIdeles Matrix
open Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {k : Type} [Field k] [CharP k 2] {cv : IsCompact (V : Set L.H)} {div : DivisionLevel r.factor V.toSubgroup}
local notation "Y" => Classes Γ V.toSubgroup → k
local notation "π" => localAction Γ k div.normalizes

local notation "K₂" => PadicAlgCl 2
local notation "O₂" => order (PadicAlgCl 2)
local notation "C" => Classes Γ V.toSubgroup → K₂
variable [Fintype (Classes Γ V.toSubgroup)] {R : Reciprocity F}
    (sq : SquareFactors Γ)
    (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)

local notation "T" => goodOperator N Γ p K₂ cv r.v
local notation "κ" => AlgebraicClosure (ZMod 2)
local notation "t" => goodOperator N Γ p κ cv r.v
local notation "ω" => localAction Γ κ div.normalizes
variable [IsUltrametricDist D] [StarRing D] [ProperSpace D] [alg : Algebra (r.v.adicCompletion F) D]
    (B : QuaternionModel (r.v.adicCompletion F) D)
    (norm : ∀ x, ‖x‖ = B.absolute x)
    (agree : ∀ g : Dˣ, B.normUnits g = 1 → r.localNorm N g = 1)
    (small : ‖(l:D)‖ < 1)


include sq ord prime odd over norm agree small in
theorem MovingConstituents.class_bound
    (h : MovingConstituents N R Γ p r cv div) :
    smallZeroQuotients t ω := by
  obtain ⟨σ,sur⟩ := padic_reduction 2
  intro x hx S
  have sm := smooth_class_action Γ κ div
  apply (dimension_iff_mod_two B norm (S.smooth sm) S.irreducible odd small).mpr
  intro d hd one
  exact quotient_fixed_of_joint_zero t ω (goodOperator_action N Γ p κ cv div)
    (fun z hz => h.fixed_joint σ sq ord prime odd over sur hd (agree d one) hz) hx S

include sq ord prime odd over norm agree small in
theorem MovingConstituents.fixed_of_squares
    (h : MovingConstituents N R Γ p r cv div)
    (x : Classes Γ V.toSubgroup → κ) (kill : ∀ q, t q (t q x) = 0)
    (d : Dˣ) (hd : d ∈ principalUnits D) (one : B.normUnits d = 1) (z : L.H) :
    x (DoubleCoset.mk Γ V.toSubgroup (z*r.factor.incl d)) =
      x (DoubleCoset.mk Γ V.toSubgroup z) := by
  have bound := h.class_bound sq ord prime odd over B norm agree small
  exact (class_zero_criterion N Γ p κ cv div B odd small norm).mp bound x kill d hd one z

end
end ACSP.LocalGroups
