import ACSP.DifferenceHeckeSpan
import ACSP.PadicReduction

/-! # Trivial action on the common kernel by lifting the values of a function

The lift is arbitrary. None of its eigenvector equations need hold
in characteristic zero. Apply elimination to its translate difference. -/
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
    (σ : order (PadicAlgCl 2) →+* k) (sq : SquareFactors Γ)
    (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    {d : Dˣ}
local notation "T" => goodOperator N Γ p K₂ cv r.v
local notation "shift" => translate K₂ Γ V.toSubgroup (r.factor.incl d)

local notation "t" => goodOperator N Γ p k cv r.v

include sq ord prime odd over in
theorem MovingConstituents.fixed_joint (sur : Function.Surjective σ)
    (h : MovingConstituents N R Γ p r cv div)
    (hd : d ∈ principalUnits D) (one : r.localNorm N d = 1)
    {x : Y} (kill : ∀ q, t q x = 0) : π d x = x := by
  choose sectionVal hval using sur
  let I := Classes Γ V.toSubgroup
  let y : I → O₂ := sectionVal ∘ x
  let up : (I → O₂) →ₛₗ[(O₂).subtype] (I → K₂) := coefficients (O₂).subtype
  let red : (I → O₂) →ₛₗ[σ] (I → k) := coefficients σ
  let A (q : N.primes V p r.v) := hecke O₂ Γ V.toSubgroup (Norms.operator cv q).S
  let z := translate O₂ Γ V.toSubgroup (r.factor.incl d) y - y
  have inj : Function.Injective up :=
    fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  have lift : red y = x := funext fun i => hval (x i)
  have eq : red z = π d x - x := by
    unfold z
    rw [map_sub,show red (translate O₂ Γ V.toSubgroup (r.factor.incl d) y) =
      π d (red y) from rfl,lift]
  have mem : up z ∈ Submodule.span K₂ (unitSystems σ (O₂).subtype T) := by
    unfold z
    rw [map_sub]
    exact h.difference_span σ sq ord prime odd over hd one (up y)
  have van (q : N.primes V p r.v) : t q (red z) = 0 := by
    rw [eq,map_sub,goodOperator_action N Γ p k cv div,kill,map_zero,sub_zero]
  apply sub_eq_zero.mp
  rw [← eq]
  exact eliminate_span σ (O₂).subtype T up red A t inj
    (fun q f => coefficients_hecke _ _ f) (fun q f => coefficients_hecke _ _ f) mem van

end
end ACSP.LocalGroups
