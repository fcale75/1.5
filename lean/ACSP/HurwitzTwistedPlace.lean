import ACSP.HurwitzChartTwist

/-! # A change of integral coordinates preserves the comparison of upper shears -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "J₆" => Fin 3 ⊕ Fin 3
open Sp Sp.Parameter
local notation "Sₚ" => GroupSp (Fin 3) ℚ_[p]
local notation "S₀" => GroupSp (Fin 3) (ZMod p)
variable {ι : Type} {L : LocalGroups ι} {S : LocalGroups.Box L}
    (i : L.Place (GroupSp (Fin 3) ℚ_[p])) (u : ℤ_[p]ˣ) (b : CompactSp p)

def twisted : L.Place (GroupSp (Fin 3) ℚ_[p]) :=
  ⟨i.v,(twist u b).trans i.chart⟩

theorem twisted_standard (h : StandardAt S i) : StandardAt S (twisted i u b) :=
  fun x => (h (twist u b x)).trans (twist_integral u b x)

theorem twisted_compatible {K : Type} [Field K] {e : ℚ_[p] ≃+* K}
    {j : GroupSp (Fin 3) K →* L.H} (h : RankTransfer.Compatible e i.factor.incl j) :
    RankTransfer.Compatible e (twisted i u b).factor.incl j := by
  obtain ⟨g,s,ns,eq⟩ := h
  refine ⟨g * (i.factor.incl (embed p b))⁻¹,(pUnit u).inv * s,
    mul_ne_zero ((pUnit u)⁻¹).ne_zero ns,fun A ha => ?_⟩
  have scale : ((pUnit u).inv * s) • A.map e.symm = (pUnit u).inv • (s • A.map e.symm) :=
    (smul_smul _ _ _).symm
  have sh : (twisted i u b).factor.incl
      (upper (((pUnit u).inv * s) • A.map e.symm) ((ha.map _).smul _)) =
      i.factor.incl (twist u b
        (upper ((pUnit u).inv • (s • A.map e.symm)) (((ha.map _).smul _).smul _))) :=
    congrArg (twisted i u b).factor.incl
      (Subtype.ext (congrArg (fun D => fromBlocks 1 D 0 1) scale))
  rw [sh,twist_shear u b _ ((ha.map e.symm).smul s),map_mul,map_mul,map_inv,← mul_assoc,eq]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem twisted_coordinates (h : StandardAt S i) (x : S.level.toSubgroup) :
    reduce p (coordinates S i h x).1 = reduce p b *
      change (fUnit u) (reduce p (coordinates S (twisted i u b) (twisted_standard i u b h) x).1)
        * (reduce p b)⁻¹ := by
  apply twist_reduction
  apply i.chart.injective
  exact (coordinates_first S i h x).trans
    (coordinates_first S (twisted i u b) (twisted_standard i u b h) x).symm

end
end ACSP.Hurwitz.Integral
