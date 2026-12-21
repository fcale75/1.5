import ACSP.DivisionNormLevel

/-! # Diagonalizing the local division action together with the auxiliary translations -/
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

open FiniteIdeles TwoLines

local notation "Oᵣ" => r.adicCompletionIntegers F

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


theorem shift_apart (out : r ∉ A) (z : Balls.Principal (chosen J d reg) m) (x : L.G r) :
    Commute (shift J d reg m z) ((L.factor r).incl x) := by
  let t := z.j
  let c := (reg t).2.some
  have ne : t.val ≠ r := fun e => out (e ▸ t.property)
  let g : SL (t.val.adicCompletion F) := z.g
  change Commute (secondLine c d J g).val ((L.factor r).incl x)
  rw [← second_SL]
  exact (L.factor t.val).apart
    ((secondGL c d J).chart (SpecialLinearGroup.toGL g)) _ (L.disjoint ne x)

include hd norm lev in
theorem division_basis (sub : A ⊆ E) (out : r ∉ A)
    (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
    (level : Y.U r = (DivisionReduction.atReduction J dv two).U) :
    ∃ (I : Type) (B₀ : Basis I (PadicAlgCl 2) (forms J Y)) (χ : I → away S E → PadicAlgCl 2)
      (lam : I → Balls.Principal (chosen J d reg) m → order (PadicAlgCl 2)),
      (∀ i q, hecke (PadicAlgCl 2) _ _ (reps J d S Y hr un q) (B₀ i) = χ i q • B₀ i) ∧
      (∀ i h, ClassSet.translate (PadicAlgCl 2) _ _ (shift J d reg m h) (B₀ i) =
        (lam i h).val • B₀ i) ∧
      ∀ i, NormEigenform (L.factor r).incl (P.norms.n r) (localUnits r) (B₀ i) := by
  have := finite_classes J Y hd norm r
  let mat := fun t : A => (principal_matrices J d Y reg m lev t).some
  have H := DivisionReduction.translations J dv two Y level
  refine H.joint (reps J d S Y hr un) (shift J d reg m)
    (representatives J d S Y hr un) (commute_hecke J d S Y hr un)
    (semisimple J d S Y hr un hd norm) (Balls.Principal.normalizes mat)
    (Balls.Principal.finite_order mat) (Balls.Principal.commute mat ?_) ?_ ?_ (shift_apart J d reg m out)
  · exact fun i j ne => lines_commute J d (reg i).2.some (reg j).2.some
      (fun e => ne (Subtype.ext e))
  · exact fun q _ hh h => away_commute J d S Y hr un q hh reg sub h.j h.g
  · exact fun q _ hh x => rep_apart J d S Y hr un q hh hr x

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
