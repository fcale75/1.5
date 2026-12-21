import ACSP.MixedCharacters
import Mathlib.Topology.Instances.ZMod

/-! # A product of cyclic quotients detected already on the closed mixed commutator group -/
namespace ACSP.OddTower
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {E A k Y : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group A]
    [Field k] [AddCommGroup Y] [Module k Y] (p : E →* A) (U : Subgroup A)
    {ℓ : ℕ} [Fact ℓ.Prime]

theorem mixed_zero (χ : V (U.comap p) (ZMod ℓ))
    (h : project (k := ZMod ℓ) p U χ = 0) (c : mixedCommutators p) :
    (onMixed p U χ).val c = 0 := by
  let f := restrict p U χ
  have inv : f ∈ invariants E p.ker (ZMod ℓ) := (Submodule.Quotient.mk_eq_zero _).mp h
  let μ : p.ker →* Multiplicative (ZMod ℓ) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (f.val x))
      (fun x y => congrArg Multiplicative.ofAdd (f.property.1 x y))
  suffices le : mixedCommutators p ≤ μ.ker from MonoidHom.mem_ker.mp (le c.property)
  apply Subgroup.topologicalClosure_minimal _ _ (f.property.2.isClosed_fiber 0)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g,x,rfl⟩
  have eq := congrArg (fun z : V p.ker (ZMod ℓ) => z.val x) (inv g⁻¹)
  rw [onV_apply,inv_inv] at eq
  change f.val ((g • x) * x⁻¹) = 0
  rw [f.property.1,eq,at_inv,add_neg_cancel]

def coordinates (χ : ℕ → V (U.comap p) (ZMod ℓ)) : p.ker →* Multiplicative (ℕ → ZMod ℓ) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (fun i => (restrict p U (χ i)).val x))
    (fun x y => congrArg Multiplicative.ofAdd
      (funext fun i => (restrict p U (χ i)).property.1 x y))

omit [IsTopologicalGroup E] in
theorem continuous_coordinates (χ : ℕ → V (U.comap p) (ZMod ℓ)) :
    Continuous (coordinates p U χ) :=
  show Continuous (fun x => fun i => (restrict p U (χ i)).val x) from
    continuous_pi fun i => (restrict p U (χ i)).property.2.continuous

theorem independent_coordinates (χ : ℕ → V (U.comap p) (ZMod ℓ))
    (onto : Function.Surjective (fun c : mixedCommutators p => fun i => (onMixed p U (χ i)).val c)) :
    LinearIndependent (ZMod ℓ) (fun i => project (k := ZMod ℓ) p U (χ i)) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  obtain ⟨c,hc⟩ := onto (fun j => if j = i then 1 else 0)
  let e : V (U.comap p) (ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := {
    toFun f := (onMixed p U f).val c
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have eq (j : ℕ) : e (χ j) = if j = i then 1 else 0 := congrFun hc j
  have z : e (∑ j ∈ s, g j • χ j) = 0 :=
    mixed_zero p U _ (by rw [map_sum]; simp only [map_smul]; exact h) c
  simpa [map_sum,eq,hi] using z

variable {p U}

theorem tower_product [CompactSpace p.ker] (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ]
    (T : Y →ₗ[k] V (U.comap p) k)
    (inj : Function.Injective ((project p U).comp T)) (big : ¬ Module.Finite k Y) :
    ∃ χ : ℕ → V (U.comap p) (ZMod ℓ),
      LinearIndependent (ZMod ℓ) (fun i => project (k := ZMod ℓ) p U (χ i)) ∧
      Function.Surjective ((coordinates p U χ).comp (mixedCommutators p).subtype) := by
  obtain ⟨χ,c,diag,low⟩ := triangular_tower ℓ T inj big
  have : CompactSpace (mixedCommutators p) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  have onto := all_values (fun i => onMixed p U (χ i)) c diag low
  exact ⟨χ,independent_coordinates p U χ onto,fun a => onto a.toAdd⟩

end
end ACSP.OddTower

