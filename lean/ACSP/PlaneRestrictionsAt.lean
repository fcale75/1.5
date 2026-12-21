import ACSP.PlaneProjection
import ACSP.PlaneClassical
import ACSP.AdelicPlane

/-!
# Restricting the plane argument to the subgroups used in Theorem B

The full adelic and norm-one groups are built from the local groups. A
single finite set of places suffices for both approximation arguments.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace PlaneCoordinates
variable {Y : AmbientPlane B d M} {P : LocalGroups.LocalNorms (F := F) L}
    {C : PlaneCoordinates r Y P}

open Picard Depth
variable {U : OpenSubgroup M.H} {D₀ : C.Definite}
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {w : Place B ℚ_[m]} {x : Place B ℚ_[n]}

structure Good (D₀ : C.Definite) (U : OpenSubgroup M.H) (x : Place B ℚ_[t]) where
  s : C.SplitLine x
  central : Y.CentralAt U (EmbeddingPrime.place x.σ)
  classical : ClassicalAt D₀ s
  coordinate : (x.coordinate d).map s.ambient.place.factor.incl ≤ adelic Y.diagonal (B.stabilizer d)
  special : ∀ z : B.PlaneFrame d,
    (x.subgroup z).map s.ambient.place.factor.incl ≤ adelic Y.diagonal (specialGroup z)

def Good.aux (g : Good D₀ U x) : AuxiliaryFactor (p Y.diagonal U) (j Y.diagonal U) x :=
  g.s.ambient.auxiliary g.central

structure Joint (C : PlaneCoordinates r Y P)
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (x : Place B ℚ_[n]) where
  Z : Y.Matrices
  div : C.w ∈ Set.range Z.index
  split : ∀ i, Z.AtSplit (v i)
  aux : Z.AtSplit x

def Comparison (H : C.Family v) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (z : B.PlaneFrame d) (σ : Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) →* adelic Y.diagonal (specialGroup z)),
    H.factors.atSplit.BasisAt z (adelic Y.diagonal (specialGroup z)).subtype σ →
    ∀ a Z, (∀ h, IsUnit (Z h)) →
      Sim.Cohomology (t := t) (q := a) (I := F →ₐ[ℚ] ℚ_[t])
        (Coeff ℓ) (Arithmetic.diagonal Y.diagonal (specialGroup z))
        (σ.comp (splitMap (PadicInt.subring t) t (2*a) Z))

structure Choices (D₀ : C.Definite) (U : OpenSubgroup M.H)
    (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) where
  st : SplitAt F t
  gt : r.p < t
  field : ∀ i, (v i).σ = i.toRingHom
  g : ∀ i, Good D₀ U (v i)

namespace Choices
variable (R : Choices D₀ U v)

def family : C.Family v := ⟨R.st,R.gt,R.field,fun i => (R.g i).s⟩

def coordinate (b : Good D₀ U x) (J : C.Joint v x) :
    CoordinateData R.family.factors b.aux C.points.normOne.range where
  inside := b.coordinate
  line := R.family.line
  projection _ := J.Z.projection
  splitKer i := J.Z.split_kernel (R.g i).s.ambient ⟨_,(J.split i).eq⟩
  divKer _ := J.Z.div_kernel C J.div
  auxKer _ := J.Z.part_kernel b.s.ambient ⟨_,J.aux.eq⟩

def unitary (b : Good D₀ U x) (J : C.Joint v x) (coh : Comparison R.family ℓ) :
    UnitaryData R.family.factors.atSplit b.aux ℓ where
  projection := J.Z.projection
  splitCt i := (J.split i).continuous
  auxCt := J.aux.continuous
  split z i := (R.g i).special z
  aux := b.special
  cohomology := coh

set_option maxHeartbeats 1000000 in
def inputs (units : FiniteIdeles.Chevalley F)
    (cp : CompactSpace (P.norms.ν.ker ⧸ C.points.normOne.range))
    (tm : t < m) (a : Good D₀ U w) (b : Good D₀ U x)
    (cen : Y.CentralAt U C.w) (J : C.Joint v x) (coh : Comparison R.family ℓ) :
    AdelicInputs r Y.diagonal U P.norms.ν.ker v w x ℓ where
  factors := R.family.factors
  first := a.aux
  second := b.aux
  rational := R.family.rational
  away i := (R.g i).s.ambient.place.disjoint a.s.ambient.place
    (EmbeddingPrime.disjoint _ _ tm.ne)
  awayR g := by
    let _ : Fact r.p.Prime := ⟨r.prime⟩
    have ne := (EmbeddingPrime.away w.σ C.over (ne_of_gt (R.gt.trans tm))).symm
    change C.group.symm ((M.factor C.w).proj
      ((M.factor (EmbeddingPrime.place w.σ)).incl (a.s.ambient.e g))) = 1
    rw [M.disjoint ne,map_one]
  central i := by
    have e : (R.family.factors.split i).incl.range =
        (M.factor (EmbeddingPrime.place (v i).σ)).incl.range := (R.g i).s.ambient.place.range
    rw [e]
    exact (R.g i).central
  centralR := by
    have e : R.family.factors.div.incl.range = (M.factor C.w).incl.range := C.range
    rw [e]
    exact cen
  definite := R.family.definite D₀ units cp (fun i => (R.g i).classical)
  coordinate := R.coordinate b J
  unitary := R.unitary b J coh

end Choices
end PlaneCoordinates
end
end ACSP.Arithmetic
