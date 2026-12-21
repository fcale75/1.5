import ACSP.LineLevels

/-! # Scalar ideles and quadratic characters in the split case -/
namespace ACSP.LocalGroups
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet Sp.Line FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {t : ℕ} [Fact t.Prime] (R : Points B N)
    (p : LocalGroups.Split N ℚ_[t]) {i : SL ℚ_[t] →* N.ν.ker}
    (e : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = (i g).val)
    (cp : CompactSpace (N.ν.ker ⧸ R.normOne.range))
    (hd : B.definite) (ch : Chevalley F)
local notation "T" => N.ν.ker
local notation "O" => PadicInt.subring t
local notation "k" => Coeff 2

def Points.lineKernel (v : HeightOneSpectrum (𝓞 F)) :
    NormKernel N.ν R.diagonal.range R.normOne.range N.ν.ker.subtype where
  emb := IsEmbedding.subtypeVal
  kernel := Subgroup.range_subtype _
  points := (R.rational_range (ContinuousMulEquiv.refl _) v).symm
  classes := by
    let _ := FiniteIdeles.separated F
    exact CompactClasses.of_kernel (e := N.ν.ker.subtype) IsEmbedding.subtypeVal
      (Subgroup.range_subtype _) N.continuous _ cp
  K := R.scalars.K
  compact := R.scalars.compact
  central := R.scalars.center

namespace Split

structure RamifiedSign (p : LocalGroups.Split N ℚ_[t]) where
  χ : 𝔸ᶠ[F]ˣ →* Hecke.C2
  lc : IsLocallyConstant χ
  trivial : ∀ a : Fˣ, χ ((data F).δ a) = 1
  ram : ∃ g, integralGL O g ∧ normSign N.ν χ (p.factor.incl g) = true

theorem choose_sign (test : TestsAway F) (u : UnitClasses O) : Nonempty p.RamifiedSign := by
  let _ : CompactSpace (O) := PadicInt.compactSpace t
  have op : IsOpen ((O) : Set ℚ_[t]) := by
    change IsOpen {x : ℚ_[t] | ‖x‖ ≤ 1}
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : ℚ_[t]) one_ne_zero
  obtain ⟨χ,lc,tr,ram⟩ := p.determinant.character u op N.continuous p.inc test
  exact ⟨⟨χ,lc,tr,ram⟩⟩

variable {p} (E : p.RamifiedSign)
local notation "ε" => normSign N.ν (RamifiedSign.χ E)

include hd in
theorem RamifiedSign.sign : Sign N.ν.ker.subtype R.diagonal.range (ε) :=
  B.sign_of_norm E.χ hd R.rational_norm (Subgroup.range_subtype _) (fun a _ => E.trivial a)

def RamifiedSign.levels (u : UnitClasses O) (c : ℚ_[t]ˣ) :
    SplitLevels O (R.lineKernel cp p.v) i c u.d (ε) := by
  let _ : CompactSpace (O) := PadicInt.compactSpace t
  have op : IsOpen ((O) : Set ℚ_[t]) := by
    change IsOpen {x : ℚ_[t] | ‖x‖ ≤ 1}
    simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : ℚ_[t]) one_ne_zero
  let H := p.fullLevel e c op E.lc E.ram
  exact (H.product (E.sign R hd) u).levels (R.lineKernel cp p.v) N.continuous ch (by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(R.rational_norm x).symm⟩) (R.scalars.square B R.rational_norm)

end Split

end
end ACSP.LocalGroups
