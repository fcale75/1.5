import ACSP.LineApproximation

/-!
# Levels for the definite quotient with two split places

At the first place use the conjugate by diag(c,1) of the full integral
group. One quadratic character works for every c, since conjugation
does not change the reduced norm.
-/
namespace ACSP.LocalGroups.Split
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet Sp.Line FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F D K : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} [Field K] [TopologicalSpace K]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    (p : LocalGroups.Split N K) {i : SL K →* N.ν.ker}
    (e : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = (i g).val)
local notation "T" => N.ν.ker

variable [IsTopologicalRing K] [T2Space K] (c : Kˣ)
    {O : Subring K} [CompactSpace O] (op : IsOpen (O : Set K))

open SplitCoordinates in
def adjusted : LocalGroups.Split N K where
  v := p.v
  field := p.field
  chart := {
    toMulEquiv := (MulAut.conj (dilation c)).symm.trans p.chart.toMulEquiv
    continuous_toFun := p.chart.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)
    continuous_invFun := (continuous_const.mul p.chart.symm.continuous).mul continuous_const }
  det g := by
    change (N.n p.v (p.chart ((dilation c)⁻¹ * g * dilation c))).val = _
    rw [p.det,← GeneralLinearGroup.val_det_apply,← GeneralLinearGroup.val_det_apply,
      map_mul,map_mul,map_inv,mul_comm _ (GeneralLinearGroup.det g),inv_mul_cancel_right]

omit [T2Space K] in
include e in
theorem adjusted_SL (g : SL K) :
    (p.adjusted c).factor.incl (SpecialLinearGroup.toGL (twist c g)) = (i g).val := by
  change p.factor.incl ((MulAut.conj (SplitCoordinates.dilation c)).symm
    (SpecialLinearGroup.toGL (twist c g))) = _
  rw [← SplitCoordinates.twist_conj,MulEquiv.symm_apply_apply,e]

def unramifiedLevel (O : Subring K) (V : OpenSubgroup L.H) : Prop :=
  IsCompact (V : Set L.H) ∧
  (∀ u ∈ V, integralGL O (p.factor.proj u)) ∧
  ∀ g, integralGL O g → p.factor.incl g ∈ V

variable {χ : 𝔸ᶠ[F]ˣ →* Hecke.C2}
local notation "ε" => normSign N.ν χ

def levelsAt (O : Subring K) (χ : 𝔸ᶠ[F]ˣ →* Hecke.C2) (V : OpenSubgroup L.H) : Prop :=
  p.unramifiedLevel O V ∧ ∀ x ∈ V, p.factor.proj x = 1 → normSign N.ν χ x = false

include op in
theorem choose_level (lc : IsLocallyConstant χ) {B : Set L.H} (nB : B ∈ 𝓝 1) :
    ∃ V : OpenSubgroup L.H, p.levelsAt O χ V ∧ ∀ x ∈ V, p.factor.outside x ∈ B := by
  have sgn : IsLocallyConstant (ε) := (lc.comp_continuous N.continuous).comp Hecke.bit
  have sign : {x | (ε) x = false} ∈ 𝓝 (1 : L.H) := by
    apply (sgn.isOpen_fiber false).mem_nhds
    change (ε) 1 = false
    rw [normSign,map_one,map_one]
    decide
  obtain ⟨W,cw,sub⟩ := compact_level (inter_mem nB sign)
  let U := fullGL op
  let V := p.factor.replaceFactor U W p.inc p.pr
  have away (x : L.H) (hx : x ∈ V) : p.factor.outside x ∈ W :=
    ((p.factor.mem_replace p.inc p.pr U W).mp hx).2
  refine ⟨V,⟨⟨p.factor.compact_replace p.inc p.pr U W (fullGL.compact op) cw,?_,?_⟩,?_⟩,
    fun x hx => (sub (away x hx)).1⟩
  · intro x hx
    exact (fullGL.mem op _).mp ((p.factor.mem_replace p.inc p.pr U W).mp hx).1
  · intro g hg
    exact (p.factor.incl_replace p.inc p.pr U W g).mpr ((fullGL.mem op g).mpr hg)
  intro x hx h
  have a := away x hx
  rw [p.factor.outside_eq h] at a
  exact (sub a).2

omit [T2Space K] in
theorem adjusted_norm (g : GL (Fin 2) K) :
    N.ν ((p.adjusted c).factor.incl g) = N.ν (p.factor.incl g) := by
  let h := SplitCoordinates.dilation c
  change N.ν (p.factor.incl (h⁻¹ * g * h)) = _
  simp only [map_mul,map_inv]
  rw [mul_comm _ (N.ν (p.factor.incl g)),inv_mul_cancel_right]

def fullLevel (lc : IsLocallyConstant χ)
    (ram : ∃ g, integralGL O g ∧ (ε) (p.factor.incl g) = true) :
    FullSplitLevel O N.ν N.ν.ker.subtype i c (ε) where
  p := p.v
  v := (p.adjusted c).factor
  atSL := p.adjusted_SL e c
  one t := (p.adjusted c).determinant.one (MonoidHom.mem_ker.mp t.property)
  support := (p.adjusted c).determinant.support
  ram := by
    obtain ⟨g,hg,s⟩ := ram
    refine ⟨g,hg,?_⟩
    rw [normSign,p.adjusted_norm]
    exact s
  good := {U | (p.adjusted c).levelsAt O χ U}
  compact _ h := h.1.1
  integral _ h := h.1.2.1
  full _ h := h.1.2.2
  trivial _ h := h.2
  away _ h := (p.adjusted c).choose_level op lc h

end
end ACSP.LocalGroups.Split
