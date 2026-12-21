import ACSP.HeckeUnitSpan
import ACSP.NonzeroGoodTrace
import ACSP.ClassZeroCriterion
import ACSP.TameClassTest

/-! # The translate difference lies in the span of the eigenforms
with at least one nonzero eigenvalue modulo two. -/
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
    (σ : order (PadicAlgCl 2) →+* k) (sq : SquareFactors Γ)
    (ord : N.StandardAlmostEverywhere)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    {d : Dˣ}
local notation "T" => goodOperator N Γ p K₂ cv r.v
local notation "shift" => translate K₂ Γ V.toSubgroup (r.factor.incl d)

include sq ord prime odd over in
theorem MovingConstituents.difference_span
    (h : MovingConstituents N R Γ p r cv div)
    (hd : d ∈ principalUnits D) (one : r.localNorm N d = 1) (x : C) :
    shift x - x ∈ Submodule.span K₂ (unitSystems σ (O₂).subtype T) := by
  let M := (Submodule.span K₂ (unitSystems σ (O₂).subtype T)).comap (shift - LinearMap.id)
  suffices full : M = ⊤ from (show x ∈ M by rw [full]; trivial)
  apply Norms.separate (N := N) (p := p) (r := r.v) cv sq
  · rintro f ⟨χ,hχ⟩
    have fix : shift f = f := by
      funext c
      rw [← out_eq' c,translate_apply (div.normalizes d),hχ,hχ,map_mul,Place.trivial_norm one,mul_one]
    change shift f - f ∈ Submodule.span K₂ (unitSystems σ (O₂).subtype T)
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
  change shift f - f ∈ Submodule.span K₂ (unitSystems σ (O₂).subtype T)
  by_cases fx : shift f = f
  · rw [fx,sub_self]
    exact Submodule.zero_mem _
  obtain ⟨ρ,ct,_,tr,test⟩ := h a W sub ne stable irr ⟨f,hf,d,hd,one,fx⟩
  let J := integralModel ρ ct
  obtain ⟨q,hq,nz⟩ := nonzero_good_trace σ J ct prime odd over test (Norms.good_cofinite ord cv p r.v)
  have both : shift f - f ∈ W := W.sub_mem (stable d f hf) hf
  refine Submodule.subset_span (show shift f - f ∈ unitSystems σ (O₂).subtype T from ?_)
  refine ⟨fun z => (J.τ (R.frob z.val)).val.trace,fun z => ?_,⟨q,hq⟩,nz⟩
  change T z (shift f - f) = ((J.τ (R.frob z.val)).val.trace).val • (shift f - f)
  rw [J.trace,← tr]
  exact (sub both).2 z

end
end ACSP.LocalGroups
