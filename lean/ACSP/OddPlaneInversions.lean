import ACSP.FiniteInvertedAction
import ACSP.CentralOddPlane

/-! # Inverting only the ramified place and sufficiently large auxiliary primes -/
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

variable {V : DivisionModel r} {Z : LocalAlgebras B P}
    {Q : Y.LocalActions} {std : Q.standard}
    {Δ : (V.coordinates Z Q std).Definite}

variable [IsTotallyReal F]

set_option maxHeartbeats 1800000 in
theorem adelic_of_abelian_action [Group.IsPerfect (r.group d)] (hd : B.definite)
    (strong : Q.SplitStrong) (surf : Q.Surfaces) (forms : ClassicalForms Δ)
    (cp : IsCompact (U : Set M.H)) (dense : DenseRange Y.diagonal)
    (perf : Dense (commutator M.H : Set M.H))
    (division : AbelianAway Y.diagonal V.v)
    (split : ∃ b : ℕ, ∀ (t : ℕ) [Fact t.Prime], b < t → SplitAt F t →
      ∀ x : Place B ℚ_[t], AbelianAway Y.diagonal x.prime) :
    AdelicHypotheses r Y.diagonal U P.norms.ν.ker := by
  obtain ⟨bound,form⟩ := forms
  obtain ⟨cut,aux⟩ := split
  have : Group.IsPerfect (M.G V.v) :=
    Group.IsPerfect.ofSurjective (f := (V.group Q).toMonoidHom) (V.group Q).surjective
  have atDivision := division.centrality U cp dense perf
  let good (t : ℕ) [Fact t.Prime] (gt : max r.p (max bound cut) < t) (large : 3 < t)
      (st : SplitAt F t) (x : Place B ℚ_[t]) : Good Δ U x := by
    have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[t]) := Sp.perfect
    have : Group.IsPerfect (M.G x.prime) :=
      Group.IsPerfect.ofSurjective (f := (Q.chart x).e.toMonoidHom) (Q.chart x).e.surjective
    have h₀ := max_lt_iff.mp gt
    have h₁ := max_lt_iff.mp h₀.2
    exact ⟨(V.multiplicative Z Q std).splitLine x,
      (aux t h₁.2 st x).centrality U cp dense perf,form t (max_lt h₀.1 h₁.1) large st x,
      strong.coordinate x,fun z => strong.special z x⟩
  intro ℓ hℓ
  obtain ⟨b,coh⟩ := surf ℓ
  refine ⟨max (max bound cut) b,?_⟩
  intro t m n pt pm pn gt large ne tm mn st sm sn v hv w x
  have h := max_lt_iff.mp gt
  have h' := max_lt_iff.mp h.2
  have ht := max_lt h.1 h'.1
  have tn := tm.trans mn
  let R : Choices Δ U v := ⟨st,h.1,hv,fun i => good t ht large st (v i)⟩
  let a := good m (ht.trans tm) (large.trans tm) sm w
  let c := good n (ht.trans tn) (large.trans tn) sn x
  let J := (V.coordinates Z Q std).joint v x Q
  exact ⟨R.inputs Δ.reciprocity.toFrobeniusPlaces.chevalley Z.compact_normOne tm a c
    atDivision J (comparison_of_surfaces _ ne hd (coh t h'.2 large ne st v hv))⟩

end PlaneCoordinates
end
end ACSP.Arithmetic

