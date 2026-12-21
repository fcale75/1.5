import ACSP.AuxiliaryTraceComparison
import ACSP.ResidualDeterminant

/-! # The comparison for forms with trivial central character before reduction -/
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


variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}

variable (Y : L.Box)

variable (reg : ∀ q : A, regularAt B q.val) (m : A → ℕ)
    (lev : ∀ q : A, Y.U q.val = localLevel J d (reg q).2.some (m q))


open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "V₀" => withScalars J.points.scalar Y.level.toSubgroup
variable (σ : order (PadicAlgCl 2) →+* Coeff 2)
    (f : forms J Y) (a : away S E → PadicAlgCl 2)


def ClassicalAttachment (atTwo : (Galois F →* GL (Fin 2) (order K₂)) → Prop) : Prop :=
  ∃ ρ : Galois F →* GL (Fin 2) (order K₂), (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ q : away S E, a q = (ρ (C.frob q.val.val)).val.trace.val) ∧
    (∀ᶠ v in cofinite, (ρ (C.frob v)).val.det.val = (v.asIdeal.absNorm : K₂)) ∧
    (∀ v ∉ E, C.inertia v ≤ ρ.ker) ∧
    (moves J d Y reg m f → PrincipalComparison J d C Y reg f ρ ∧
      (Absolute ((GeneralLinearGroup.map σ).comp ρ) → atTwo ρ))

theorem ClassicalAttachment.reduce {atTwo : (Galois F →* GL (Fin 2) (order K₂)) → Prop}
    (one : ∀ q : A, degreeOne q.val) (nz : f ≠ 0)
    (h : ClassicalAttachment J d S C Y reg m σ f a atTwo) :
    ∃ ρ : Galois F →* GL (Fin 2) (order K₂), (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q : away S E, a q = (ρ (C.frob q.val.val)).val.trace.val) ∧
      (moves J d Y reg m f →
        let τ := (GeneralLinearGroup.map σ).comp ρ
        TwoLines.outside C.inertia E ≤ τ.ker ∧ (∀ g, σ (ρ g).val.det = 1) ∧
        (∀ l : A, Nonempty (TwoLines.LocalTransfer (chosen J d reg l) f (inc J d reg l) σ
          τ (C.decomposition l.val) (localWild C l.val))) ∧
        (Absolute τ → atTwo ρ)) := by
  obtain ⟨ρ,ct,trace,det,ur,compat⟩ := h
  refine ⟨ρ,ct,trace,fun mv => ?_⟩
  obtain ⟨tr,localTwo⟩ := compat mv
  refine ⟨?_,residual_determinant C σ ct det,tr.transfer J d C Y reg σ f ρ one nz,localTwo⟩
  apply iSup_le
  intro v
  apply iSup_le
  intro hv g hg
  exact MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp (ur v hv hg),map_one])

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
