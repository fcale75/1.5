import ACSP.ParitySemisimple
import ACSP.ParityLayer
import ACSP.PadicReduction

/-! # Simultaneous eigenforms with specified principal translations -/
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

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (hr : r ∈ E) (un : regularOff J d Y E)

variable (hd : B.definite) (norm : B.NormTheorem)
    (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))



open Hecke

def inc (t : A) : GL (Fin 2) (chosen J d reg t).P →* L.H :=
  (secondGL (reg t).2.some d J).factor.incl

include lev in
theorem principal_at (t : A) :
    Balls.PrincipalAt P.norms.ν.ker.subtype J.points.scalar Y.level.toSubgroup
      (chosen J d reg t) (m t) (inc J d reg t) :=
  at_level J d _ (reg t).1 (m t) Y (lev t)

include lev in
theorem principal_matrices (t : A) :
    Nonempty (Balls.PrincipalMatrices P.norms.ν.ker.subtype
      (withScalars J.points.scalar Y.level.toSubgroup) (chosen J d reg t) (m t)) := by
  have H := (principal_at J d Y reg m lev t).layer J.points.central
    (units J d (reg t).2.some (reg t).1) (zero J d (reg t).2.some (reg t).1) (two t.val (reg t).1)
  exact ⟨H.some.matrices⟩

def shift (h : Balls.Principal (chosen J d reg) m) : L.H :=
  P.norms.ν.ker.subtype h.element

abbrev forms := Classes J.points.diagonal.range
    (withScalars J.points.scalar Y.level.toSubgroup) → PadicAlgCl 2

include hd norm lev in
theorem simultaneous (sub : A ⊆ E) :
    ∃ (I : Type) (B₀ : Basis I (PadicAlgCl 2) (forms J Y)) (χ : I → away S E → PadicAlgCl 2)
      (lam : I → Balls.Principal (chosen J d reg) m → order (PadicAlgCl 2)),
      (∀ i q, hecke (PadicAlgCl 2) _ _ (reps J d S Y hr un q) (B₀ i) = χ i q • B₀ i) ∧
      (∀ i h, ClassSet.translate (PadicAlgCl 2) _ _ (shift J d reg m h) (B₀ i) =
        (lam i h).val • B₀ i) := by
  have := finite_classes J Y hd norm r
  let mat := fun t : A => (principal_matrices J d Y reg m lev t).some
  refine joint_translations (reps J d S Y hr un) (shift J d reg m)
    (representatives J d S Y hr un) (commute_hecke J d S Y hr un)
    (semisimple J d S Y hr un hd norm) (Balls.Principal.normalizes mat)
    (Balls.Principal.finite_order mat) (Balls.Principal.commute mat ?_) ?_
  · exact fun i j ne => lines_commute J d (reg i).2.some (reg j).2.some
      (fun e => ne (Subtype.ext e))
  · exact fun q _ hh h => away_commute J d S Y hr un q hh reg sub h.j h.g

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

