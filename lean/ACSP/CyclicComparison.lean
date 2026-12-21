import ACSP.CyclicSpectrum

/-! # Removing the characters of the reduced norm from the comparison -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open OddDivision Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {K : Type} [Field K] [CharZero K]
local notation "Y" => Classes Γ V.toSubgroup → K
local notation "K₂" => PadicAlgCl 2


local notation "Pl" => HeightOneSpectrum (𝓞 F)

local notation "C" => Classes Γ V.toSubgroup → K₂
local notation "O₂" => order K₂
variable [Fintype (Classes Γ V.toSubgroup)]
    (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
local notation "ω" => localAction Γ K₂ div.normalizes



variable {cv div} {d : Dˣ} {n : ℕ}
local notation "g₀" => r.factor.incl d
local notation "shift" => translate K₂ Γ V.toSubgroup g₀
local notation "Q₀" => N.primes V p r.v

variable {T K₀ : Type} [Group T] [Field K₀] [TopologicalSpace K₀]
    {e : T →* L.H} {i : Sp.Line.SL K₀ →* T} {u : T}
    {χ : 𝔸ᶠ[F]ˣ →* Hecke.C2}

set_option maxHeartbeats 1400000 in
theorem adjusted_comparison (s : Split N K₀) (χ₀ : Associated R χ)
    (atSL : ∀ g, s.factor.incl (SpecialLinearGroup.toGL g) = e (i g))
    (triv : ∀ x ∈ V, s.factor.proj x = 1 → normSign N.ν χ x = false)
    (sgn : Sign e Γ (normSign N.ν χ)) (apart : ∀ g, u*i g = i g*u)
    (big : N.primes V s.v r.v ∈ Filter.cofinite)
    (ram : ∃ g ∈ R.inertia s.v, bit (χ₀.η g) = true)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (eq : g₀ = e u) (normal : g₀ ∈ Subgroup.normalizer (V : Set L.H))
    (period : Odd n) (hn : g₀ ^ n ∈ V) {b : O₂} (ib : b * (n : O₂) = 1)
    (span : Submodule.span K₂ {f : C | AdjustedForm N R s.v r d n b cv f} = ⊤) :
    ClassSet.Arithmetic (AlgebraicClosure (ZMod 2)) e i u Γ V.toSubgroup (normSign N.ν χ) := by
  classical
  let A := {f : C | AdjustedForm N R s.v r d n b cv f}
  obtain ⟨J,a,_,sp,ind⟩ := exists_linearIndependent' K₂ (Subtype.val : A → C)
  rw [Subtype.range_val,show Submodule.span K₂ A = ⊤ from span] at sp
  let B := Module.Basis.mk ind sp.ge
  have h (j : J) : AdjustedForm N R s.v r d n b cv (B j) := by
    rw [show B j = (a j).val from Module.Basis.mk_apply _ _ _]
    exact (a j).property
  choose ρ ct unr eig fixed using h
  let P : GaloisFamily K₂ J (N.primes V s.v r.v) := {
    decay := by simpa only [Nat.cast_ofNat] using padic_small 2
    Γ := Galois F
    frob := fun q => R.frob q.val
    density := by
      apply (R.toFrobeniusPlaces.dense big).mono
      rintro g ⟨q,hq,z⟩
      exact ⟨⟨q,hq⟩,z⟩
    ρ := ρ
    cont := ct
    ε := χ₀.η
    lc := χ₀.lc
    atP := R.inertia s.v
    unram := unr
    ramified := ram
    wild := R.wild r.v
    cp := isCompact_iff_compactSpace.mp (R.closed r.v).isCompact
    odd := fun H => by
      obtain ⟨m,hm⟩ := R.powers r.v l prime over H
      rw [hm]
      exact odd.pow }
  let H := Norms.operator (N := N) (p := s.v) (r := r.v) cv
  rw [eq] at normal hn
  refine adjusted_arithmetic sgn apart normal period hn P (padic_reduction 2).choose
    (padic_reduction 2).choose_spec (fun q => (H q).S) (fun q => (H q).representatives)
    ?_ ?_ ?_ B ib ?_ ?_
  · intro q z hz
    rw [← eq]
    exact (H q).away (L.disjoint q.property.second (r.chart d)) hz
  · intro q g z hz
    rw [← atSL]
    exact (H q).away (L.disjoint q.property.first (s.chart (SpecialLinearGroup.toGL g))) hz
  · intro q z hz
    exact ((H q).sign sgn (fun x hx => s.unramified r triv q _ (q.property.full.proj x hx)) hz).trans
      (Split.sign_at_good (p := s) (r := r) χ₀ triv cv q)
  · rw [← eq]
    exact eig
  · rw [← eq]
    exact fixed

end
end ACSP.LocalGroups
