import ACSP.BlockIntegral
import ACSP.OddProductDimension

/-!
# Odd ramification for adelic isometry groups

The local groups are the isometry groups of the completed quaternionic
forms with the matrix topology. The rational maps, the induced level,
the inclusion of the plane and the symplectic identifications at a
split prime are all determined by the local groups.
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

variable {I : Type} [Fintype I] [DecidableEq I] {a : Fin 3 ⊕ I → Fˣ}
    {N : LocalGroups (HeightOneSpectrum (𝓞 F))} {Y : AmbientPlane B (a ∘ Sum.inl) M}
    {ρ : (B.hermitian a).group →* N.H} {U : OpenSubgroup N.H}

namespace IsometryFactors

variable (S : IsometryFactors B (a ∘ Sum.inl) M) (T : IsometryFactors B a N)
    (s : S.standard) (u : T.standard)

def productPlane (s : S.standard) (u : T.standard) :
    ProductPlane (S.plane s) (T.diagonal u) where
  toInclusion := S.inclusion T s u
  rational := S.diagonal_block T s u

def centralAt (u : T.standard) (U : OpenSubgroup N.H) (v : Pl) :=
  Centrality (p (T.diagonal u) U).ker (p (T.diagonal u) U) (N.factor v).incl.range

def invertedAt (u : T.standard) (U : OpenSubgroup N.H) (v : Pl) :=
  InvertedCSP (T.diagonal u) (N.factor v).incl.range U

theorem at_split (x : Place B ℚ_[t]) (cp : IsCompact (U : Set N.H))
    (dense : DenseRange (T.diagonal u)) (csp : T.invertedAt u U x.prime) :
    T.centralAt u U x.prime := by
  have : Group.IsPerfect (GroupSp (Fin 3 ⊕ I) ℚ_[t]) := Sp.perfect
  have : Group.IsPerfect (N.G x.prime) :=
    Group.IsPerfect.ofSurjective (f := (T.chart x).toMonoidHom) (T.chart x).surjective
  exact central_after_inverting (T.diagonal u) U (N.factor x.prime) cp dense csp

def atPrime (x : Place B ℚ_[t]) (h : T.centralAt u U x.prime) :
    ProductPlane.At (T.diagonal u) U x where
  chart := T.chart x
  scalar := T.chart_rational x
  central := h

variable {P : LocalGroups.LocalNorms (F := F) L} {V : DivisionModel r}
    {Z : LocalAlgebras B P}
    {Δ : (V.coordinates Z (S.actions s) (S.plane_standard s)).Definite}
    [CharZero D] [CharZero K] [CharZero A] [NormedStarGroup A] [IsUltrametricDist A]
    [Group.IsPerfect (r.group (a ∘ Sum.inl))]
    [IsSimpleGroup (r.group (a ∘ Sum.inl) ⧸ Subgroup.center (r.group (a ∘ Sum.inl)))]
    [Group.IsPerfect (B.hermitian a).group]

set_option maxHeartbeats 1600000 in
theorem odd_isometries (cp : IsCompact (U : Set N.H))
    (dense : DenseRange (T.diagonal u)) (plane : DenseRange (S.diagonal s))
    (positive : ∀ i, i ≠ Sum.inl 0 → a i = 1) (hd : B.definite) (norm : B.NormTheorem)
    (x : Place B ℚ_[t]) (csp : T.invertedAt u U x.prime)
    (H : PlaneCoordinates.Hypotheses Δ ((S.productPlane T s u).embedding.level U))
    (κ : (p (T.diagonal u) U).ker →* Multiplicative (ZMod 2)) (ck : Continuous κ)
    (surj : Function.Surjective κ) (met : Metaplectic (GroupOf (T.diagonal u) U) κ) :
    ∃ e : Ab (congruence (T.diagonal u) U cp).ker ≃ₜ+ ZMod 2,
      ∀ z : (congruence (T.diagonal u) U cp).ker,
      e (Additive.ofMul (Kernel.q _ z)) = (κ (kernelEquiv (T.diagonal u) U cp z)).toAdd :=
  (S.productPlane T s u).odd_product cp plane positive hd norm dense (T.atPrime u x (T.at_split u x cp dense csp))
    H κ ck surj met

end IsometryFactors
end
end ACSP.Arithmetic
