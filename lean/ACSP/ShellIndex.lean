import ACSP.ShellTransform

/-! # Indexing norm shells and computing the transformed coefficients -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel ClassSet Picard
open WithZero FiniteIdeles IsLocalRing
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    (C : QuaternionModel (v.adicCompletion F) D) {k : Type} [Field k]
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

open Weil
variable {E : Type} [AddCommGroup E] [Module k E] {τ : Dˣ →* E ≃ₗ[k] E}
    {x : E} {l : E →ₗ[k] k} {d : Dˣ}
    (norm : ∀ u, ‖u‖ = C.absolute u)

variable {ψ : v.adicCompletion F →+ Additive kˣ} {a : ℕ} {δ : ℝ}
local notation "Ψ" => traceCharacter C ψ

/-- Minus the order of the reduced norm. -/
def shellIndex (g : Dˣ) : ℤ := log (Valued.v (C.nrd g.val))

theorem exp_shellIndex (g : Dˣ) : exp (shellIndex C g) = Valued.v (C.nrd g.val) :=
  exp_log (Valued.v.ne_zero_iff.mpr (mt (C.nrd_eq_zero _).mp g.ne_zero))

theorem shellIndex_mul (g h : Dˣ) :
    shellIndex C (g*h) = shellIndex C g + shellIndex C h := by
  apply exp_inj.mp
  rw [exp_add,exp_shellIndex,exp_shellIndex,exp_shellIndex,Units.val_mul,C.nrd_mul,map_mul]

theorem shellIndex_mem (g : Dˣ) : g.val ∈ shell C a ↔ shellIndex C g = a := by
  change Valued.v (C.nrd g.val) = exp (a : ℤ) ↔ _
  rw [← exp_shellIndex,exp_inj]

include norm in
theorem same_index {g h : Dˣ} (he : ‖g.val‖ = ‖h.val‖) :
    shellIndex C g = shellIndex C h := by
  apply exp_inj.mp
  rw [exp_shellIndex,exp_shellIndex,le_antisymm_iff,← not_lt,← not_lt,
    reduced_lt C norm,reduced_lt C norm,he]
  simp

variable {c : kˣ} {ε : ℝ}

include norm in
theorem GaussLaw.coefficient (law : GaussLaw C ψ τ a c) (S : UnitReps D δ)
    (T : UnitReps D ε) (b y : Dˣ) (f : S.I → k) (x : E) (res : Resolves (Ψ) τ (y*b) ε) :
    dualSum (Ψ) τ S T b y f x =
      if shellIndex C y + shellIndex C b = a then
        ((Fintype.card T.I : k) * c.val) • directSum τ S b f x else 0 := by
  have sc (i : S.I) (t : E) :
      shellSum (Ψ) τ T (y * (S.rep i * b)) t =
      (if shellIndex C y + shellIndex C b = a then
        (Fintype.card T.I : k) * c.val else 0) • t := by
    have eq : ‖(y * (S.rep i * b)).val‖ = ‖(y*b).val‖ := by
      simp only [Units.val_mul,norm_mul,S.norm,one_mul]
    have mem : (y * (S.rep i * b)).val ∈ shell C a ↔ shellIndex C y + shellIndex C b = a := by
      rw [shellIndex_mem,same_index C norm eq,shellIndex_mul]
    have act := law _ _ T (res.same eq)
    split
    · exact act.1 (mem.mpr ‹_›) t
    · rw [zero_smul]
      exact act.2 (mt mem.mp ‹_›) t
  rw [dualSum_of_scalar S T b y f x sc]
  split <;> simp

end
end ACSP.OddDivision
