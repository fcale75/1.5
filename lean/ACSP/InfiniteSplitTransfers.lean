import ACSP.SplitFactorInfinite
import ACSP.SplitEpsilonConductors
import ACSP.HilbertSteinberg
import ACSP.LocalInvariants

/-! # Restricting the transfer family to the factors that actually occur -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles
open Hermitian Hermitian.QuaternionModel Weil Picard Sp.Line
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)
local notation "K" => v.adicCompletion F
local notation "Spl" => B.completed v ≃ₐ[v.adicCompletion F] Matrix (Fin 2) (Fin 2) (v.adicCompletion F)

open QuadraticForms OddDivision LocalInertia Kirillov
local notation "Pl" => HeightOneSpectrum (𝓞 F)

def InfiniteOddFactors (forms : Set (FiniteFactors F)) : Set (FiniteFactors F) :=
  {π ∈ forms | ∀ w : Pl, AwayFromTwo w → ¬ FiniteDimensional ℂ (π w).V}

def MatchesExponent (forms : Set (FiniteFactors F)) (ll : Correspondence F) : Prop :=
  ∀ π ∈ forms, ∀ w : Pl, AwayFromTwo w →
    ∀ {p : (w.adicCompletion F)ˣ} (M : Model (π w).act p) (a : ℕ),
      M.exponent a → (ll w (π w)).artin a

variable {J} {forms : Set (FiniteFactors F)} {ll : Correspondence F}

theorem MatchesExponent.restrict (h : MatchesExponent forms ll) :
    SplitEpsilon (InfiniteOddFactors forms) ll :=
  fun π mem w odd => ⟨mem.2 w odd,h π mem.1 w odd⟩

theorem OddSplitJL.infinite (h : OddSplitJL J forms) (sp : B.splitAway) :
    OddSplitJL J (InfiniteOddFactors forms) := by
  intro W c σ ad χ lc fin rat sc
  obtain ⟨π,mem,f⟩ := h W c ad χ lc fin rat sc
  exact ⟨π,⟨mem,fun w odd => splitTransfer.infinite J c ad
    (sp w ((awayFromTwo_iff w).mp odd)) (f w odd)⟩,f⟩

theorem ParityJL.infinite {jl : ParityDivisionJL L v}
    (h : ParityJL J v forms jl) (sp : B.splitAway) :
    ParityJL J v (InfiniteOddFactors forms) jl := by
  intro W c σ ad χ lc fin rat sc
  obtain ⟨π,mem,f,t⟩ := h W c ad χ lc fin rat sc
  exact ⟨π,⟨mem,fun w odd => splitTransfer.infinite J c ad
    (sp w ((awayFromTwo_iff w).mp odd)) (f w odd)⟩,f,t⟩

end
end ACSP.LocalGroups
