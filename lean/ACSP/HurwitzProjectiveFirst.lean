import ACSP.HurwitzProjectiveComparison

/-! # Agreement with both projective groups used in the first-level computation -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words Sp FiniteModel LevelSpace
open groupCohomology OddDivision
local notation "Q₀" => IsometryFactors.actions (factors hamilton signature)
  (standard hamilton signature)
variable {L : LocalGroups (HeightOneSpectrum (𝓞 ℚ))}
    {P : LocalGroups.LocalNorms (F := ℚ) L}
    {J : LocalAlgebras hamilton P}

variable (inputs : ArithmeticInputs J) (cover : HoroballCover)
open Sp.Parameter.Depth
variable (A : CubicLevel cover)
variable {p : ℕ} [Fact p.Prime] (large : 2 < p)
local notation "w₀" => primeAt p
local notation "o₀" => primeAt_odd p large
local notation "c₀" => Nonempty.some (hamilton_integral (primeAt p) (primeAt_odd p large))
local notation "m₀" => generator_mem (primeAt p) (primeUnit_value p)
local notation "Γ₀" j:max => principalGroup inputs cover A large j

variable {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (S : Splitting (ZMod p))

include large in
theorem first_lift (words : lift.q = liftWords cover)
    (red : ∀ x, (lift.r x).val = S.six x) :
    liftedGamma p = lift.level := by
  obtain ⟨e,ct,rev⟩ := primeAt_field p
  ext g
  rw [lifted_mem cover,lift.mem,words]
  have t := order_congruence p (c₀) large 1 g
  rw [linear_principal (primeAt p) e ct rev (c₀) (o₀) lift S red,pow_one] at t
  exact and_congr_right fun _ => t.symm

include large in
theorem first_image (words : lift.q = liftWords cover)
    (red : ∀ x, (lift.r x).val = S.six x)
    (U : Subgroup Projective) (pre : U.comap wordMap = N) :
    gamma p = U := by
  rw [← project_level,first_lift cover large lift S words red]
  ext g
  constructor
  · rintro ⟨x,h,rfl⟩
    have hx : lift.q x ∈ N := (lift.toLevel ⟨x,h⟩).property
    rw [words,← pre,Subgroup.mem_comap,recover_linear] at hx
    exact hx
  intro hg
  obtain ⟨w,rfl⟩ := word_surjective g
  have hw : w ∈ N := by rw [← pre]; exact hg
  obtain ⟨x,hx⟩ := lift.bijective.2 ⟨w,hw⟩
  have h : lift.q x.val = w := congrArg Subtype.val hx
  rw [words] at h
  exact ⟨x.val,x.property,(recover_linear cover x.val).symm.trans (congrArg wordMap h)⟩

include cover in
theorem gamma_three : gamma 3 = gammaThree :=
  first_image cover (by decide : 2 < 3) (integralThree cover) residue3 rfl (fun _ => rfl)
    gammaThree (level_preimage _ (third_root omegaThree) (projective3 quotientThree))

include cover in
theorem gamma_five : gamma 5 = gammaFive :=
  first_image cover (by decide : 2 < 5) (integralFive cover) residue5 rfl (fun _ => rfl)
    gammaFive (level_preimage _ (third_root omegaThree) (projective5 quotientFive))

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
