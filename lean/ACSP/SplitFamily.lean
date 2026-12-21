import ACSP.OddPlaneProduct
import ACSP.AxisSetup

/-!
# Completely split primes for the unitary comparison

The unitary argument uses all places over t and one place at each of
two larger rational primes. None of the three choices uses a finite
place at which the quaternion algebra is a division algebra.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} {U : OpenSubgroup M.H}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace AmbientPlane.LocalActions

structure AuxiliaryPrimes (B : QuaternionModel F D) (ℓ : ℕ) [Fact ℓ.Prime] where
  t : ℕ
  m : ℕ
  n : ℕ
  [pt : Fact t.Prime]
  [pm : Fact m.Prime]
  [pn : Fact n.Prime]
  large : 3 < t
  ne : ℓ ≠ t
  tm : t < m
  mn : m < n
  st : SplitAt F t
  sm : SplitAt F m
  sn : SplitAt F n
  v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]
  field : ∀ i, (v i).σ = i.toRingHom
  w : Place B ℚ_[m]
  x : Place B ℚ_[n]
  params : Parameters (Coeff ℓ) t

attribute [instance] AuxiliaryPrimes.pt AuxiliaryPrimes.pm AuxiliaryPrimes.pn

theorem AuxiliaryPrimes.above (B : QuaternionModel F D) (ℓ : ℕ) [Fact ℓ.Prime] (b : ℕ) :
    ∃ A : AuxiliaryPrimes B ℓ, b < A.t := by
  obtain ⟨t,pt,gt,large,ne,st,⟨params⟩,v,field⟩ := B.places ℓ b
  obtain ⟨m,pm,tm,sm,⟨w⟩⟩ := further_place B ℓ t
  obtain ⟨n,pn,mn,sn,⟨x⟩⟩ := further_place B ℓ m
  exact ⟨⟨t,m,n,large,ne,tm,mn,st,sm,sn,v,field,w,x,params⟩,gt⟩

variable (Q : Y.LocalActions) (A : AuxiliaryPrimes B ℓ)

def splitFactors : SplitPlaces A.v M.H where
  split i := (Q.chart (A.v i)).place.factor
  disjoint i j ne := (Q.chart (A.v i)).place.disjoint (Q.chart (A.v j)).place (by
    change EmbeddingPrime.place (A.v i).σ ≠ EmbeddingPrime.place (A.v j).σ
    rw [A.field,A.field]
    exact fun h => ne (EmbeddingPrime.injective A.st h))
  cont i := (Q.chart (A.v i)).place.inc
  part i := (Q.chart (A.v i)).place.part

def comparison : Prop :=
  ∀ (z : B.PlaneFrame d) (σ : Split ℚ_[A.t] (F →ₐ[ℚ] ℚ_[A.t]) →* adelic Y.diagonal (specialGroup z)),
    (Q.splitFactors A).BasisAt z (adelic Y.diagonal (specialGroup z)).subtype σ →
    ∀ a Z, (∀ h, IsUnit (Z h)) →
      Sim.Cohomology (t := A.t) (q := a) (I := F →ₐ[ℚ] ℚ_[A.t])
        (Coeff ℓ) (Arithmetic.diagonal Y.diagonal (specialGroup z))
        (σ.comp (splitMap (PadicInt.subring A.t) A.t (2*a) Z))

structure Approximation (U : OpenSubgroup M.H) (x : Place B ℚ_[t]) : Prop where
  inverted : InvertedCSP Y.diagonal (M.factor x.prime).incl.range U
  coordinate : (x.coordinate d).map (Q.chart x).place.factor.incl ≤
    adelic Y.diagonal (B.stabilizer d)
  special : ∀ z : B.PlaneFrame d, (x.subgroup z).map (Q.chart x).place.factor.incl ≤
    adelic Y.diagonal (specialGroup z)

structure UnitaryHypotheses (U : OpenSubgroup M.H) : Prop where
  localGroups : ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t →
    SplitAt F t → ∀ x : Place B ℚ_[t], Q.Approximation U x
  unitary : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ, ∀ A : AuxiliaryPrimes B ℓ,
    b < A.t → Q.comparison A

variable {Q A}

theorem Approximation.central {x : Place B ℚ_[t]} (h : Q.Approximation U x)
    (cp : IsCompact (U : Set M.H)) (dense : DenseRange Y.diagonal) :
    Y.CentralAt U x.prime := by
  have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[t]) := Sp.perfect
  have : Group.IsPerfect (M.G x.prime) :=
    Group.IsPerfect.ofSurjective (f := (Q.chart x).e.toMonoidHom) (Q.chart x).e.surjective
  exact central_after_inverting Y.diagonal U (M.factor x.prime) cp dense h.inverted

structure ComparisonAt (Q : Y.LocalActions) (U : OpenSubgroup M.H)
    (A : AuxiliaryPrimes B ℓ) : Prop where
  first : ∀ i, Q.Approximation U (A.v i)
  left : Q.Approximation U A.w
  right : Q.Approximation U A.x
  coh : Q.comparison A

theorem UnitaryHypotheses.choose (h : Q.UnitaryHypotheses U) (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    ∃ A : AuxiliaryPrimes B ℓ, k < A.t ∧ Q.ComparisonAt U A := by
  obtain ⟨a,loc⟩ := h.localGroups
  obtain ⟨b,coh⟩ := h.unitary ℓ
  obtain ⟨A,hA⟩ := AuxiliaryPrimes.above B ℓ (max k (max a b))
  obtain ⟨hk,hab⟩ := max_lt_iff.mp hA
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hab
  have tn := A.tm.trans A.mn
  exact ⟨A,hk,fun i => loc A.t ha A.large A.st (A.v i),
    loc A.m (ha.trans A.tm) (A.large.trans A.tm) A.sm A.w,
    loc A.n (ha.trans tn) (A.large.trans tn) A.sn A.x,coh A hb⟩

end AmbientPlane.LocalActions
end
end ACSP.Arithmetic
