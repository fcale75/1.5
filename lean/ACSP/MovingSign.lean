import ACSP.MovingInterpolation

/-! # Opposite signs and equal ordinary Hecke operators on all differences -/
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
    (sq : SquareFactors Γ) {d : Dˣ}
local notation "t" => goodOperator N Γ p k cv r.v
local notation "shift" => translate K₂ Γ V.toSubgroup (r.factor.incl d)



include sq in
theorem MovingConstituents.paired (σ : order (PadicAlgCl 2) →+* k)
    (sur : Function.Surjective σ) (h : MovingConstituents N R Γ p r cv div)
    (hd : d ∈ principalUnits D) (one : r.localNorm N d = 1)
    (η : Galois F →* C2) (lc : IsLocallyConstant η)
    (ram : ∃ g ∈ R.inertia p, bit (η g) = true)
    (big : N.primes V p r.v ∈ Filter.cofinite) (q : N.primes V p r.v) :
    ∃ z : N.primes V p r.v, bit (η (R.frob z.val)) = !(bit (η (R.frob q.val))) ∧
      ∀ x : Y, t z (π d x - x) = t q (π d x - x) := by
  classical
  let I := Classes Γ V.toSubgroup
  let B := Pi.basisFun k I
  let up : (I → O₂) →ₛₗ[(O₂).subtype] (I → K₂) := coefficients (O₂).subtype
  let red : (I → O₂) →ₛₗ[σ] (I → k) := coefficients σ
  choose s hs using sur
  let y (j : I) : I → O₂ := s ∘ B j
  let w (j : I) := translate O₂ Γ V.toSubgroup (r.factor.incl d) (y j) - y j
  let A (z : N.primes V p r.v) := hecke O₂ Γ V.toSubgroup (Norms.operator cv z).S
  let fr (z : N.primes V p r.v) := R.frob z.val
  have dense : Dense {g | ∃ z, IsConj g (fr z)} := by
    apply (R.toFrobeniusPlaces.dense big).mono
    rintro g ⟨v,hv,u⟩
    exact ⟨⟨v,hv⟩,u⟩
  have mem (j : I) : up (w j) ∈ interpolated fr (R.inertia p) (goodOperator N Γ p K₂ cv r.v) := by
    unfold w
    rw [map_sub]
    exact h.interpolates sq hd one (up (y j))
  obtain ⟨z,hz,eq⟩ := interpolated_sign σ η lc ram dense (fun j => up (w j)) mem
    (fun v j => A v (w j)) (fun v j i => congrFun (coefficients_hecke (O₂).subtype
      (Norms.operator cv v).S (w j)) i) q
  let Δ := (π d).toLinearMap - LinearMap.id
  suffices E : (t z).comp Δ = (t q).comp Δ from ⟨z,hz,fun x => DFunLike.congr_fun E x⟩
  apply B.ext
  intro j
  have lift : red (y j) = B j := funext fun i => hs (B j i)
  have diff : red (w j) = Δ (B j) := by
    unfold w
    rw [map_sub,← lift]
    rfl
  have m (v : N.primes V p r.v) : red (A v (w j)) = t v (Δ (B j)) := by
    rw [← diff]
    exact coefficients_hecke σ _ _
  have e : red (A z (w j)) = red (A q (w j)) := funext (eq j)
  rw [m,m] at e
  exact e

end
end ACSP.LocalGroups
