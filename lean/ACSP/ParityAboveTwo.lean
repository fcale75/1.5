import ACSP.ParityAtCompletion

/-!
# Assembling the parity argument at each place above two

The valuation of two in the completed integer ring is the ramification
index. In the split case use the point 1. In the division case lift
the required norm unit, then use the same approximation argument.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

local notation "Oᵣ" => r.adicCompletionIntegers F
local notation "Ωᵣ" => AlgebraicClosure (r.adicCompletion F)

variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) (R : ReductionAtTwo B r)
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

set_option maxHeartbeats 2200000 in
theorem comparison_at_two (norm : B.NormTheorem)
    {T : Counting Pl} (ch : T.Chebotarev C.frob)
    (w : Pl) (two : (2 : 𝓞 F) ∈ w.asIdeal) (input : comparisons J d S good C w two) :
    Balls.AtTwo F D (T.restrict S)
      (fun r : S => secondBall (good r).2.some d J (good r).1)
      J.points.normOne.range (B.divisionAt w) (localDegree w) := by
  have : CharZero (w.adicCompletionIntegers F) :=
    (algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F)).charZero
  have deg : localDegree w = w.asIdeal.inertiaDeg ℤ *
      (IsDiscreteValuationRing.addVal (w.adicCompletionIntegers F) 2).toNat := by
    rw [(LocalHamilton.local_data w two).2]
    rfl
  obtain ⟨u,ne,⟨c⟩⟩ := auxiliary_integral B w
  have : Group.IsPerfect (SL (u.adicCompletion F)) := SplitSL.perfect
  rcases input with ⟨no,levels⟩ | ⟨yes,law,levels⟩
  · let R := SplitReduction.atSplit two no
    have near := SplitReduction.atSplit_near two no
    refine Balls.AtTwo.arithmetic (E := fun q : Pl => q.adicCompletion F)
      (δ := (data F).δ) (π := FiniteIdeles.component) (e := P.norms.ν.ker.subtype)
      (ν := P.norms.ν) (Γ := J.points.diagonal.range) (s := J.points.scalar)
      (j := R.withSigns J) (p := R.reduceFirst) (i := secondLine c d J) (place := Subtype.val)
      (frob := C.frob) (prime := below) (I := C.inertia) (loc := C.decomposition)
      (wild := localWild C) (θ₀ := twistBy J) (L₂ := C.completion w)
      (radicand_local B w (w.asIdeal.inertiaDeg ℤ)) deg ?_
    obtain ⟨A,ring,algebra,domain,dvr,root⟩ := quadratic_order w
    refine Or.inl ⟨no,A,ring,algebra,domain,dvr,
      (inferInstance : Algebra (w.adicCompletionIntegers F) (AlgebraicClosure (w.adicCompletion F))),
      integralGalois w,1,R.allowed,
      fun _ _ => rfl,root,C.decomposition_continuous w,integer_rings_at w,
      map_one _,⟨R.input J d S good C _ c ne ch _ near (by rw [map_one]; exact one_ne_zero) levels⟩⟩
  let R := DivisionReduction.atDivision yes two
  have near (x) (hx : x ∈ unitPoint B w) : R.neighborhood x :=
    DivisionReduction.atDivision_near yes two x (unitPoint_norm hx)
  refine Balls.AtTwo.arithmetic (E := fun q : Pl => q.adicCompletion F)
    (δ := (data F).δ) (π := FiniteIdeles.component) (e := P.norms.ν.ker.subtype)
    (ν := P.norms.ν) (Γ := J.points.diagonal.range) (s := J.points.scalar)
    (j := R.withSigns J) (p := R.reduceFirst) (i := secondLine c d J) (place := Subtype.val)
    (frob := C.frob) (prime := below) (I := C.inertia) (loc := C.decomposition)
    (wild := localWild C) (θ₀ := twistBy J) (L₂ := C.completion w)
    (radicand_local B w (w.asIdeal.inertiaDeg ℤ)) deg ?_
  refine Or.inr ⟨yes,(w.adicCompletionIntegers F).subtype,unitPoint B w,unitPoint_onto norm w,
    ?_,law⟩
  exact fun x hx _ => ⟨R.allowed,
    ⟨R.input J d S good C _ c ne ch x (near x hx) (unitPoint_ne hx) levels⟩⟩

theorem parity_of_comparisons (norm : B.NormTheorem)
    {T : Counting Pl} (pos : T.Positive Set.univ) (ch : T.Chebotarev C.frob)
    (inputs : ∀ r : Pl, ∀ two : (2 : 𝓞 F) ∈ r.asIdeal, comparisons J d S good C r two) :
    parityAtTwo d J S good := by
  exact ⟨T,pos,fun hb w two => hb.parity (comparison_at_two J d S good C norm ch w two (inputs w two))⟩

/-- A single place with the wrong local invariant excludes a nonconstant
function in the required balls. No local transfer at other places over 2 is used. -/
theorem parity_of_one (norm : B.NormTheorem)
    {T : Counting Pl} (pos : T.Positive Set.univ) (ch : T.Chebotarev C.frob)
    (w : Pl) (two : (2 : 𝓞 F) ∈ w.asIdeal)
    (wrong : ¬ (B.divisionAt w ↔ Odd (localDegree w)))
    (input : comparisons J d S good C w two) : parityAtTwo d J S good := by
  refine ⟨T,pos,fun hb => ?_⟩
  exact (wrong (hb.parity (comparison_at_two J d S good C norm ch w two input))).elim

end FiniteIsometries
end
end ACSP.Arithmetic
