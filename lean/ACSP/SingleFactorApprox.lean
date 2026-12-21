import ACSP.CocompactConjugation
import ACSP.SmallCircle
import ACSP.AdelicBox
import ACSP.RecurrentPowers

/-!
# Approximation in a single factor

Keep the components away from v in an arbitrary open subgroup.
It suffices to prove density of the remaining component in local
coordinates. Powers of an element bounded away from v meet any such level.
-/
namespace ACSP.Arithmetic.SingleFactor
open Topology Filter
noncomputable section
variable {ι G : Type} [Group G] {L : LocalGroups ι} {v : ι}
    (H : Subgroup L.H) (e : G →* L.G v) (U : OpenSubgroup L.H)

/-- Local coordinates of points of H satisfying the imposed away level. -/
def atLevel : Subgroup G :=
  ((H ⊓ U.toSubgroup.comap (L.factor v).outside).map (L.factor v).proj).comap e

theorem mem_level {y : G} {g : L.H} (hg : g ∈ H) (out : (L.factor v).outside g ∈ U)
    (eq : (L.factor v).proj g = e y) : y ∈ atLevel H e U :=
  ⟨g,⟨hg,out⟩,eq⟩

theorem away_bounded (v : ι) (g : L.H)
    (cp : ∀ w, w ≠ v → InCompact (fun n : ℕ => g w ^ n)) :
    InCompact (fun n : ℕ => (L.factor v).outside g ^ n) := by
  apply InCompact.restricted
  intro w
  change InCompact (fun n : ℕ =>
    (L.factor w).proj (g * ((L.factor v).incl ((L.factor v).proj g))⁻¹) ^ n)
  by_cases eq : w = v
  · subst w
    simp only [map_mul,map_inv,(L.factor v).left,mul_inv_cancel,one_pow]
    exact InCompact.constant _
  simp only [map_mul,map_inv,L.disjoint eq,inv_one,mul_one]
  exact cp w eq

theorem power_level {g : L.H} (hg : g ∈ H)
    (cp : ∀ w, w ≠ v → InCompact (fun n : ℕ => g w ^ n))
    {y : G} (eq : (L.factor v).proj g = e y) :
    ∃ n : ℕ, 0 < n ∧ y ^ n ∈ atLevel H e U := by
  obtain ⟨n,hn,h⟩ := (away_bounded v g cp).recurrent (U.isOpen.mem_nhds U.one_mem)
  exact ⟨n,hn,mem_level H e U (H.pow_mem hg n) (by rwa [map_pow])
    (by rw [map_pow,eq,map_pow])⟩

theorem level_inside (L : LocalGroups ι) {W : Set L.H} (hW : W ∈ 𝓝 1) :
    ∃ V : OpenSubgroup L.H, (V : Set L.H) ⊆ W := by
  let B : L.Box := ⟨L.K,fun w => isCompact_iff_compactSpace.mpr (L.compact w),
    Eventually.of_forall fun _ => rfl⟩
  obtain ⟨_,sub,op,one⟩ := mem_nhds_iff.mp hW
  obtain ⟨V,o,h⟩ := Kernel.open_inside B.level.toSubgroup B.level.isOpen B.level_compact op one
  exact ⟨⟨V,o⟩,h.trans sub⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem approximate (ct : Continuous e)
    (full : ∀ U, (atLevel H e U).topologicalClosure = ⊤) (x : G) :
    (L.factor v).incl (e x) ∈ H.topologicalClosure := by
  apply mem_closure_iff_nhds.mpr
  intro W hw
  have cf : Continuous (fun z : L.H × G => z.1 * (L.factor v).incl (e z.2)) :=
    continuous_fst.mul ((L.inclusion v).comp (ct.comp continuous_snd))
  have nb : {z : L.H × G | z.1 * (L.factor v).incl (e z.2) ∈ W} ∈ 𝓝 (1,x) :=
    cf.continuousAt (by simpa using hw)
  obtain ⟨A,a,B,b,sub⟩ := mem_nhds_prod_iff.mp nb
  obtain ⟨V,le⟩ := level_inside L a
  have near : x ∈ (atLevel H e V).topologicalClosure := by rw [full]; trivial
  obtain ⟨y,hy,g,⟨hg,hv⟩,eq⟩ := mem_closure_iff_nhds.mp near B b
  refine ⟨g,?_,hg⟩
  have hit : (L.factor v).outside g * (L.factor v).incl (e y) ∈ W :=
    sub (show ((L.factor v).outside g,y) ∈ _ from ⟨le hv,hy⟩)
  rwa [← eq,(L.factor v).outside_proj] at hit

omit [IsTopologicalGroup G] in
theorem recurrent_level (emb : IsInducing e) {g : L.H} (hg : g ∈ H)
    (cp : ∀ w, InCompact (fun n : ℕ => g w ^ n))
    {y : G} (eq : (L.factor v).proj g = e y) {W : Set G} (near : W ∈ 𝓝 1) :
    ∃ n : ℕ, 0 < n ∧ y ^ n ∈ W ∧ y ^ n ∈ atLevel H e U := by
  rw [emb.nhds_eq_comap,map_one,mem_comap] at near
  obtain ⟨V,hV,sub⟩ := near
  have ct : Continuous (L.factor v).outside :=
    continuous_id.mul ((L.inclusion v).comp (L.projection v)).inv
  have hv : (L.factor v).proj ⁻¹' V ∈ 𝓝 (1 : L.H) :=
    (L.projection v).continuousAt (by rwa [map_one])
  obtain ⟨n,hn,hv,hu⟩ := (InCompact.restricted g cp).recurrent
    (inter_mem hv ((U.isOpen.preimage ct).mem_nhds (by simp)))
  have p : (L.factor v).proj (g^n) = e (y^n) := by rw [map_pow,eq,map_pow]
  exact ⟨n,hn,sub (show e (y^n) ∈ V by rw [← p]; exact hv),mem_level H e U (H.pow_mem hg n) hu p⟩

end
end ACSP.Arithmetic.SingleFactor
