import ACSP.ZeroQuotientCriterion
import ACSP.HeckeSpan

/-! # Hecke operators on a class set normalized by the division group -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain ClassSet DoubleCoset Weil OddDivision Picard
open Hermitian Hermitian.QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} (N : Norms (F := F) L)
    (Γ : Subgroup L.H) {V : OpenSubgroup L.H}
    (p : HeightOneSpectrum (𝓞 F))
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    (k : Type) [Field k] (cv : IsCompact (V : Set L.H)) (div : DivisionLevel r.factor V.toSubgroup)
local notation "Y" => Classes Γ V.toSubgroup → k
local notation "π" => localAction Γ k div.normalizes


omit [NumberField F] in
theorem smooth_class_action : Smooth π := by
  intro x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have c : Continuous (fun h => r.factor.incl (g⁻¹*h)) :=
    r.inc.comp (continuous_const.mul continuous_id)
  filter_upwards [(V.isOpen.preimage c).mem_nhds
    (show g ∈ (fun h => r.factor.incl (g⁻¹*h)) ⁻¹' (V : Set L.H) by
      rw [Set.mem_preimage,inv_mul_cancel,map_one]; exact V.one_mem)] with h hh
  funext z
  change x (DoubleCoset.mk Γ V.toSubgroup (z.out * r.factor.incl h)) =
    x (DoubleCoset.mk Γ V.toSubgroup (z.out * r.factor.incl g))
  apply congrArg x
  apply Eq.symm
  apply DoubleCoset.eq.mpr
  exact ⟨1,Γ.one_mem,r.factor.incl (g⁻¹*h),hh,by simp [mul_assoc]⟩

def goodOperator (v : HeightOneSpectrum (𝓞 F)) (q : N.primes V p v) :
    Module.End k (Y) :=
  hecke k Γ V.toSubgroup (Norms.operator cv q).S

theorem goodOperator_commute (v : HeightOneSpectrum (𝓞 F)) (q t : N.primes V p v) :
    Commute (goodOperator N Γ p k cv v q) (goodOperator N Γ p k cv v t) := by
  by_cases ne : q = t
  · rw [ne]
  exact (Norms.operator cv q).commute (Norms.operator cv t) (L.disjoint (fun e => ne (Subtype.ext e)))

theorem goodOperator_action (q : N.primes V p r.v) (g : Dˣ) (x : Y) :
    goodOperator N Γ p k cv r.v q (π g x) = π g (goodOperator N Γ p k cv r.v q x) := by
  let T := Norms.operator cv q
  exact commute_class T.representatives (div.normalizes g)
    (fun _ hd => T.away (L.disjoint q.property.second (r.chart g)) hd) x

end
end ACSP.LocalGroups
