import ACSP.UnboundedPlaces

/-! # Character vanishing with three chosen auxiliary primes -/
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


variable [CharZero D] [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]

set_option maxHeartbeats 1800000 in
theorem vanish_at_three (hd : B.definite) (norm : B.NormTheorem) (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (cp : IsCompact (U : Set M.H)) (dense : DenseRange Y.diagonal)
    (large : 3 < t) (ne : ℓ ≠ t)
    (a : AdelicInputs r Y.diagonal U P.norms.ν.ker v w x ℓ) :
    ∀ y : X (GroupOf Y.diagonal U) (p Y.diagonal U).ker (Coeff ℓ), y = 0 := by
  obtain ⟨params⟩ := parameters (k := Coeff ℓ) ne
  have coord := a.coordinate
  rw [a.definite.rational] at coord
  have props := properties Y.diagonal U cp dense
  have := compact_kernel Y.diagonal U cp
  exact plane_characters h₁ h₂ (B.sum_norms hd norm) large ne props.1 props.2.1 props.2.2
    (rational_dense Y.diagonal (cosetAction Y.diagonal U)) U.toSubgroup cp
    (U.isOpen.mem_nhds U.one_mem) a.first a.second a.away a.awayR a.central a.centralR
    (a.definite.arithmetic.input hd norm (WeilInput.canonical params large) large)
    (coord.input cp) (a.unitary.input cp ne)

variable [IsTotallyReal F]

set_option maxHeartbeats 2400000 in
theorem vanish_unbounded (hd : B.definite) (norm : B.NormTheorem) (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (strong : Q.SplitStrong) (surf : Q.Surfaces) (forms : ClassicalForms Δ)
    (cp : IsCompact (U : Set M.H)) (dense : DenseRange Y.diagonal)
    (perf : Dense (commutator M.H : Set M.H))
    (division : AbelianAway Y.diagonal V.v)
    (split : UnboundedPlaces B (AbelianAway Y.diagonal)) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ y : X (GroupOf Y.diagonal U) (p Y.diagonal U).ker (Coeff ℓ), y = 0 := by
  obtain ⟨bound,form⟩ := forms
  have : Group.IsPerfect (M.G V.v) :=
    Group.IsPerfect.ofSurjective (f := (V.group Q).toMonoidHom) (V.group Q).surjective
  have atDivision := division.centrality U cp dense perf
  let good (t : ℕ) [Fact t.Prime] (gt : max r.p bound < t) (large : 3 < t)
      (st : SplitAt F t) (x : Place B ℚ_[t]) (aux : AbelianAway Y.diagonal x.prime) :
      Good Δ U x := by
    have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[t]) := Sp.perfect
    have : Group.IsPerfect (M.G x.prime) :=
      Group.IsPerfect.ofSurjective (f := (Q.chart x).e.toMonoidHom) (Q.chart x).e.surjective
    exact ⟨(V.multiplicative Z Q std).splitLine x,aux.centrality U cp dense perf,
      form t gt large st x,strong.coordinate x,fun z => strong.special z x⟩
  obtain ⟨b,coh⟩ := surf ℓ
  obtain ⟨t,pt,gt,st,v,hv,vt⟩ := split (max (max r.p bound) (max b (max 3 ℓ)))
  obtain ⟨m,pm,tm,sm,w,wm⟩ := split.one t
  obtain ⟨n,pn,mn,sn,x,xn⟩ := split.one m
  obtain ⟨ht,hb⟩ := max_lt_iff.mp gt
  obtain ⟨big,h⟩ := max_lt_iff.mp hb
  obtain ⟨large,hl⟩ := max_lt_iff.mp h
  have ne := hl.ne
  let R : Choices Δ U v := ⟨st,(max_lt_iff.mp ht).1,hv,fun i => good t ht large st (v i) (vt i)⟩
  let a := good m (ht.trans tm) (large.trans tm) sm w wm
  let c := good n (ht.trans (tm.trans mn)) (large.trans (tm.trans mn)) sn x xn
  let J := (V.coordinates Z Q std).joint v x Q
  exact vanish_at_three (Y := Y) (P := P) hd norm h₁ h₂ cp dense large ne
    (R.inputs Δ.reciprocity.toFrobeniusPlaces.chevalley Z.compact_normOne tm a c
      atDivision J (comparison_of_surfaces _ ne hd (coh t big large ne st v hv)))

end PlaneCoordinates

end
end ACSP.Arithmetic

