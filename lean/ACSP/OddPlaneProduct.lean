import ACSP.CompactNormOne
import ACSP.CentralAfterInverting
import ACSP.DivisionCoordinates

/-!
# Theorem B for the plane in a restricted product

The statement is relative to local quaternionic identifications, the congruence subgroup
property after inverting one place,
strong approximation, the classical and unitary inputs, and the metaplectic
character. The two adelic groups and the maps between them are constructed.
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

/-- Only the arithmetic assertions at one split place. -/
structure AtPrime (D₀ : C.Definite) (U : OpenSubgroup M.H) {Q : Y.LocalActions}
    (J : C.MultiplicativeGroups Q) (x : Place B ℚ_[t]) : Prop where
  inverted : InvertedCSP Y.diagonal (M.factor x.prime).incl.range U
  classical : ClassicalAt D₀ (J.splitLine x)
  coordinate : (x.coordinate d).map (Q.chart x).place.factor.incl ≤
    adelic Y.diagonal (B.stabilizer d)
  special : ∀ z : B.PlaneFrame d, (x.subgroup z).map (Q.chart x).place.factor.incl ≤
    adelic Y.diagonal (specialGroup z)

def AtPrime.good {Q : Y.LocalActions} {J : C.MultiplicativeGroups Q}
    (h : AtPrime D₀ U J x) (cp : IsCompact (U : Set M.H))
    (dense : DenseRange Y.diagonal) : Good D₀ U x := by
  have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[n]) := Sp.perfect
  have : Group.IsPerfect (M.G x.prime) :=
    Group.IsPerfect.ofSurjective (f := (Q.chart x).e.toMonoidHom) (Q.chart x).e.surjective
  exact ⟨J.splitLine x,central_after_inverting Y.diagonal U (M.factor x.prime) cp dense h.inverted,
    h.classical,h.coordinate,h.special⟩

variable {V : DivisionModel r} {Z : LocalAlgebras B P}
    {Q : Y.LocalActions} {std : Q.standard}
    {Δ : (V.coordinates Z Q std).Definite}

structure Hypotheses (Δ : (V.coordinates Z Q std).Definite) (U : OpenSubgroup M.H) where
  units : FiniteIdeles.Chevalley F
  division : InvertedCSP Y.diagonal (M.factor V.v).incl.range U
  bound : ℕ
  good : ∀ (t : ℕ) [Fact t.Prime], max r.p bound < t → 3 < t →
    SplitAt F t → ∀ x : Place B ℚ_[t], AtPrime Δ U (V.multiplicative Z Q std) x
  comparison : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t →
    ∀ (st : SplitAt F t) (gt : r.p < t)
      (v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]) (hv : ∀ i, (v i).σ = i.toRingHom),
      Comparison (C := V.coordinates Z Q std) (v := v)
        ⟨st,gt,hv,fun i => (V.multiplicative Z Q std).splitLine (v i)⟩ ℓ

set_option maxHeartbeats 1200000 in
theorem Hypotheses.adelic [Group.IsPerfect (r.group d)] (H : Hypotheses Δ U)
    (cp : IsCompact (U : Set M.H)) (dense : DenseRange Y.diagonal) :
    AdelicHypotheses r Y.diagonal U P.norms.ν.ker := by
  have : Group.IsPerfect (M.G V.v) :=
    Group.IsPerfect.ofSurjective (f := (V.group Q).toMonoidHom) (V.group Q).surjective
  have atDivision := central_after_inverting Y.diagonal U (M.factor V.v) cp dense H.division
  intro ℓ hℓ
  obtain ⟨b,coh⟩ := H.comparison ℓ
  refine ⟨max H.bound b,?_⟩
  intro t m n pt pm pn gt large ne tm mn st sm sn v hv w x
  have h := max_lt_iff.mp gt
  have h' := max_lt_iff.mp h.2
  have ht := max_lt h.1 h'.1
  have tn := tm.trans mn
  let R : Choices Δ U v := ⟨st,h.1,hv,fun i => (H.good t ht large st (v i)).good cp dense⟩
  let a := (H.good m (ht.trans tm) (large.trans tm) sm w).good cp dense
  let c := (H.good n (ht.trans tn) (large.trans tn) sn x).good cp dense
  let J := (V.coordinates Z Q std).joint v x Q
  exact ⟨R.inputs H.units Z.compact_normOne tm a c atDivision J (coh t h'.2 large ne st h.1 v hv)⟩

variable [CharZero D] [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]
    [Group.IsPerfect (B.hermitian d).group]

set_option maxHeartbeats 1300000 in
theorem odd_plane_product (H : Hypotheses Δ U) (cp : IsCompact (U : Set M.H))
    (dense : DenseRange Y.diagonal) (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (hd : B.definite) (norm : B.NormTheorem)
    (κ : (p Y.diagonal U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf Y.diagonal U) κ) :
    ∃ e : Ab (congruence Y.diagonal U cp).ker ≃ₜ+ ZMod 2,
      ∀ a : (congruence Y.diagonal U cp).ker,
        e (Additive.ofMul (Kernel.q _ a)) = (κ (kernelEquiv Y.diagonal U cp a)).toAdd :=
  odd_adelic_plane Y.diagonal U cp dense h₁ h₂ hd norm (H.adelic cp dense) κ ck surj met

end PlaneCoordinates
end
end ACSP.Arithmetic
