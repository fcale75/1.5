import ACSP.ParityHecke

/-! # The determinant of each Hecke representative has valuation one up to sign -/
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


theorem integral_norm (P : LocalGroups.LocalNorms (F := F) L) (q : Pl)
    (g : L.H) (hg : g ∈ Y.level) : FiniteIdeles.val q (P.norms.ν g) = 1 :=
  valuation_trivial Y.level_compact ((FiniteIdeles.val q).comp P.norms.ν)
    ((locally_constant q).comp_continuous P.norms.continuous) g hg

theorem scalar_even (w : Pl) (g : L.H)
    (hg : g ∈ withScalars J.points.scalar Y.level.toSubgroup) :
    Even (FiniteIdeles.val w (P.norms.ν g)).toAdd := by
  obtain ⟨z,b,hb,rfl⟩ := ((scalars J).mem _).mp hg
  rw [map_mul,map_mul,scalar_square,integral_norm Y P w _ hb,mul_one,map_pow,sq]
  exact ⟨_,rfl⟩

theorem rep_value (q : away S E) {g : L.H} (hg : g ∈ reps J d S Y hr un q) :
    (FiniteIdeles.val q.val.val (P.norms.ν g)).toAdd = -1 := by
  let p := primeAt J d S Y hr un q
  let Q := LocalGroups.Norms.operator Y.level_compact p
  obtain ⟨u,rfl⟩ := Q.support hg
  unfold HeckePlace.localRep
  rw [map_mul,map_mul,integral_norm Y P _ _ (Q.level _ u.property),one_mul]
  have e : FiniteIdeles.val p.val (P.norms.ν Q.element) = Multiplicative.ofAdd (-1 : ℤ) := by
    apply WithZero.coe_injective
    rw [coe_val]
    exact LocalGroups.Norms.norm_operator Y.level_compact p
  exact congrArg Multiplicative.toAdd e

theorem rep_other (q : away S E) {g : L.H} (hg : g ∈ reps J d S Y hr un q)
    {w : Pl} (ne : w ≠ q.val.val) : FiniteIdeles.val w (P.norms.ν g) = 1 := by
  obtain ⟨u,rfl⟩ := rep_support J d S Y hr un q hg
  apply WithZero.coe_injective
  rw [coe_val,P.norms.support _ u _ ne,map_one,WithZero.coe_one]

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

