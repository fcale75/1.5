import ACSP.InterpolatedSign

/-! # Interpolation on the differences at the division place

Only the constituents moved by the given principal unit contribute.
Here we use unramifiedness at p, independently of the wild inertia test. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain ClassSet DoubleCoset Weil OddDivision Picard
open Hecke FiniteIdeles Matrix
open Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {k : Type} [Field k] [CharP k 2] {cv : IsCompact (V : Set L.H)} {div : DivisionLevel r.factor V.toSubgroup}
local notation "Y" => Classes Γ V.toSubgroup → k
local notation "π" => localAction Γ k div.normalizes

local notation "K₂" => PadicAlgCl 2
local notation "O₂" => order (PadicAlgCl 2)
local notation "C" => Classes Γ V.toSubgroup → K₂
variable [Fintype (Classes Γ V.toSubgroup)] {R : Reciprocity F}
    (sq : SquareFactors Γ) {d : Dˣ}
local notation "T" => goodOperator N Γ p K₂ cv r.v
local notation "shift" => translate K₂ Γ V.toSubgroup (r.factor.incl d)


include sq in
theorem MovingConstituents.interpolates
    (h : MovingConstituents N R Γ p r cv div)
    (hd : d ∈ principalUnits D) (one : r.localNorm N d = 1) (x : C) :
    shift x - x ∈ interpolated (fun q : N.primes V p r.v => R.frob q.val) (R.inertia p) T := by
  let M := (interpolated (fun q : N.primes V p r.v => R.frob q.val) (R.inertia p) T).comap (shift - LinearMap.id)
  suffices full : M = ⊤ from (show x ∈ M by rw [full]; trivial)
  apply Norms.separate (N := N) (p := p) (r := r.v) cv sq
  · rintro f ⟨χ,hχ⟩
    have fix : shift f = f := by
      funext c
      rw [← out_eq' c,translate_apply (div.normalizes d),hχ,hχ,map_mul,Place.trivial_norm one,mul_one]
    change shift f - f ∈ interpolated (fun q : N.primes V p r.v => R.frob q.val) (R.inertia p) T
    rw [fix,sub_self]
    exact Submodule.zero_mem _
  intro y _ orth a eig
  have := finite_action (Γ := Γ) (K := K₂) div.normalizes
  suffices le : cuspSpace N Γ cv a ≤ M from le ⟨orth,eig⟩
  apply finite_constituents (cusp_stable cv a sq div)
  intro W sub stable irr
  by_cases ne : W = ⊥
  · exact ne.le.trans bot_le
  intro f hf
  change shift f - f ∈ interpolated (fun q : N.primes V p r.v => R.frob q.val) (R.inertia p) T
  by_cases fx : shift f = f
  · rw [fx,sub_self]
    exact Submodule.zero_mem _
  obtain ⟨ρ,ct,unr,tr,_⟩ := h a W sub ne stable irr ⟨f,hf,d,hd,one,fx⟩
  have both : shift f - f ∈ W := W.sub_mem (stable d f hf) hf
  apply trace_interpolated _ _ _ ρ ct unr
  intro z
  change T z (shift f - f) = (ρ (R.frob z.val)).val.trace • (shift f - f)
  rw [← tr]
  exact (sub both).2 z

end
end ACSP.LocalGroups
