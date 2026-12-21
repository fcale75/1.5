import ACSP.ProductPlane
import ACSP.OddPlaneProduct
import ACSP.OddDimension

/-! # Odd ramification in a restricted product in any quaternionic dimension -/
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

variable {I : Type} [Fintype I] [DecidableEq I] {a : Fin 3 ⊕ I → Fˣ}
    {N : LocalGroups (HeightOneSpectrum (𝓞 F))} {Y : AmbientPlane B (a ∘ Sum.inl) M}
    {ρ : (B.hermitian a).group →* N.H} {U : OpenSubgroup N.H}

namespace ProductPlane
variable {P : LocalGroups.LocalNorms (F := F) L} {V : DivisionModel r}
    {Q : Y.LocalActions} {std : Q.standard} {Z : LocalAlgebras B P}
    {Δ : (V.coordinates Z Q std).Definite} {x : Place B ℚ_[t]}
    [CharZero D] [CharZero K] [CharZero A] [NormedStarGroup A] [IsUltrametricDist A]
    [Group.IsPerfect (r.group (a ∘ Sum.inl))]
    [IsSimpleGroup (r.group (a ∘ Sum.inl) ⧸ Subgroup.center (r.group (a ∘ Sum.inl)))]
    (E : ProductPlane Y ρ) (cp : IsCompact (U : Set N.H))
    (plane : DenseRange Y.diagonal) (positive : ∀ i, i ≠ Sum.inl 0 → a i = 1)
    (hd : B.definite) (norm : B.NormTheorem)

set_option maxHeartbeats 1500000 in
omit [DecidableEq I] in
include cp plane positive hd norm in
theorem vanish (H : PlaneCoordinates.Hypotheses Δ (E.embedding.level U)) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ),
      invariantCharacters (planeDiagonal ρ) (planeLevel ρ U) k := by
  intro ℓ hl
  obtain ⟨k,f,h,z⟩ := (H.adelic (E.embedding.level_compact U cp) plane).vanish (E.embedding.level_compact U cp) plane
    (positive _ (by simp)) (positive _ (by simp)) hd norm ℓ hl
  exact ⟨k,f,h,E.embedding.vanish U plane cp z⟩

set_option maxHeartbeats 1500000 in
include cp plane positive hd norm in
theorem odd_product [Group.IsPerfect (B.hermitian a).group]
    (dense : DenseRange ρ) (W : At ρ U x)
    (H : PlaneCoordinates.Hypotheses Δ (E.embedding.level U))
    (κ : (p ρ U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf ρ U) κ) :
    ∃ e : Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2, ∀ z : (congruence ρ U cp).ker,
      e (Additive.ofMul (Kernel.q _ z)) = (κ (kernelEquiv ρ U cp z)).toAdd :=
  from_coordinates cp dense positive hd norm (E.place Q W plane) κ ck surj met
    (E.vanish cp plane positive hd norm H)

end ProductPlane
end
end ACSP.Arithmetic
