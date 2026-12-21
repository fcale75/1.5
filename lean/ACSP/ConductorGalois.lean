import ACSP.GoodPrimeGalois
import ACSP.SwanAtOdd
import ACSP.DivisionUnitEquation

/-! # From a local zeta equation to the tame comparison on the class space -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable (P : Points B N)
local notation "G" => P.diagonal.range
local notation "Y" => Classes (G) V.toSubgroup → K₂
open OddDivision
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

def ConductorGalois (r : L.Place Dˣ) [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D) : Prop :=
  ∀ (V : OpenSubgroup L.H) (cv : IsCompact (V : Set L.H))
    (div : DivisionLevel r.factor V.toSubgroup) [Fintype (Classes (G) V.toSubgroup)]
    (a : N.primes V r.v r.v → K₂) (f : Classes (G) V.toSubgroup → K₂),
    f ∈ cuspSpace (r := r) N (G) cv a → f ≠ 0 → CentralEigen P f →
    ∃ ρ : Galois F →* GL (Fin 2) K₂, (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
      (∀ q, a q = (ρ ((R).frob q.val)).val.trace) ∧ MatchesCenter P r.v r.v cv f ρ ∧
      (∀ q : N.primes V r.v r.v, (R).inertia q.val ≤ ρ.ker) ∧
      ∃ s : ℕ, LocalInertia.Swan (ρ.comp ((R).decomposition r.v)) s ∧
        ∀ y, UnitEquation C s (fun u => localAction (G) K₂ div.normalizes u f y)

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

theorem ConductorGalois.good [IsUltrametricDist D]
    (norm : ∀ x, ‖x‖ = C.absolute x) (h : ConductorGalois P r C) :
    GoodPrimeGalois P r := by
  intro V cv div fin a f cusp ne center
  obtain ⟨ρ,ct,tr,cen,ur,s,cond,fe⟩ := h V cv div a f cusp ne center
  refine ⟨ρ,ct,tr,cen,ur,fun tame d hd _ => ?_⟩
  have zero : s = 0 := cond.zero _ fun g hg =>
    MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (tame ⟨g,hg,rfl⟩))
  subst s
  have sq (x) : ‖C.nrd x‖ = ‖x‖^2 := by rw [norm,absolute,Real.sq_sqrt (norm_nonneg _)]
  have unit : localUnit C d := by
    unfold localUnit
    rw [← Valued.toNormedField.norm_eq_one_iff,sq,ClassSet.small_unit hd,one_pow]
  have small : Valued.v (C.nrd (d.val - 1)) < WithZero.exp (-(0:ℕ) : ℤ) := by
    rw [Nat.cast_zero,neg_zero,WithZero.exp_zero,← Valued.toNormedField.norm_lt_one_iff,sq]
    exact pow_lt_one₀ (norm_nonneg _) hd (by decide)
  funext y
  have e := (fe y).fixed C unit small
  rw [map_one] at e
  exact e

end
end ACSP.LocalGroups
