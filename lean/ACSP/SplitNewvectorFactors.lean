import ACSP.SplitNewvectorGalois

/-! # From the ordinary newvector conductor to the twisted fixed vector -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel Weil Picard Arithmetic
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {Z : LocalNorms (F := F) L}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    (J : LocalAlgebras B Z)
    (e : PadicAlgCl 2 ≃+* ℂ)
local notation "K₂" => PadicAlgCl 2
local notation "Rec" => QuadraticForms.quadraticReciprocity F
local notation "Δ" => J.points.diagonal.range
local notation "N" => Z.norms
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
open Sp.Line OddDivision QuadraticForms ClassSet.Neighbor Arithmetic.FiniteIsometries
variable {t : ℕ} [Fact t.Prime] (s : Split Z.norms ℚ_[t])
    {K : Type} [NormedField K] (r : Split Z.norms K)

variable [IsUltrametricDist K] [ProperSpace K]

theorem SplitNewvectorGalois.factors {O : Subring K} {m : ℕ}
    (odd : (2 : 𝓞 F) ∉ r.v.asIdeal) (small : ‖(below r.v : K)‖ < 1)
    (bound : ∀ z ∈ O, ‖z‖ ≤ 1) (nz : (m:K) ≠ 0) (lt : ‖(m:K)‖ < 1)
    (h : SplitNewvectorGalois J e s r) : SplitFactorGalois J e s r O m := by
  intro X add mod σ inf M sm ad irr sph Y addY modY nt τ sn adm ir tensor
  obtain ⟨ρ,ct,unr,good,_⟩ := h σ inf M sm ad irr sph τ sn adm ir tensor
  refine ⟨ρ,ct,unr,good,?_⟩
  intro sc
  let i := r.chart.toHomeomorph
  have : TotallyDisconnectedSpace (GL (Fin 2) K) := ⟨isTotallyDisconnected_of_image
    i.continuous.continuousOn i.injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have : LocallyCompactSpace (L.G r.v) := L.locally_compact r.v
  have : LocallyCompactSpace (GL (Fin 2) K) := i.isClosedEmbedding.locallyCompactSpace
  obtain ⟨ω,lc,central⟩ := gl_central_character τ sn adm ir
  have po := below_prime r.v
  have oo := po.odd_of_ne_two (by
    intro h
    have hm := below_mem r.v
    rw [h,Nat.cast_ofNat] at hm
    exact odd hm)
  obtain ⟨n,tame,kill⟩ := FiniteIdeles.CentralTwist.simultaneous ρ ω po oo
    (below_mem r.v) small lc ct sc
  obtain ⟨a,level,le⟩ := SplitNewvectorGalois.tame_conductor J e s r σ τ inf M sm ad irr sph
    sn adm ir tensor ω central ρ ct good n tame odd h
  obtain ⟨y,ny,fix⟩ := newvector_principal τ ω bound nz lt central kill level le
  exact ⟨y,ny,ω^n,fix⟩

end
end ACSP.LocalGroups
