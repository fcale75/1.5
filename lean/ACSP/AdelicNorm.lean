import ACSP.AdelicCompact
import ACSP.IdeleProduct

/-!
# Reduced norms on restricted products

A continuous local norm is integral on any compact subgroup. Local
surjectivity and surjectivity on the unit groups outside finitely
many places give a surjective norm on the finite adeles.
-/
namespace ACSP.LocalGroups
open Filter Topology RestrictedProduct NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles
open scoped NumberField.AdeleRing Valued
noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : Type} [Group A] [TopologicalSpace A]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

theorem compact_units (v : Pl) {f : A →* (v.adicCompletion F)ˣ} (ct : Continuous f)
    {K : Subgroup A} (cp : IsCompact (K : Set A)) (x : A) (hx : x ∈ K) :
    f x ∈ localUnits v := by
  have c : Continuous (fun a => ‖(f a).val‖) := (Units.continuous_val.comp ct).norm
  obtain ⟨y,hy,top⟩ := cp.exists_isMaxOn ⟨1,K.one_mem⟩ c.continuousOn
  have small (a : A) (ha : a ∈ K) : (f a).val ∈ v.adicCompletionIntegers F := by
    have le : ‖(f (a*y)).val‖ ≤ ‖(f y).val‖ := top (K.mul_mem ha hy)
    rw [map_mul,Units.val_mul,norm_mul] at le
    rw [mem_adicCompletionIntegers,← Valued.toNormedField.norm_le_one_iff]
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (f y).ne_zero)).mp (by rwa [one_mul])
  refine ⟨small x hx,?_⟩
  change ((f x)⁻¹).val ∈ v.adicCompletionIntegers F
  rw [← map_inv]
  exact small x⁻¹ (K.inv_mem hx)

variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}

structure Norms (L : LocalGroups (HeightOneSpectrum (𝓞 F))) where
  n : ∀ v, L.G v →* (v.adicCompletion F)ˣ
  ct : ∀ v, Continuous (n v)
  surj : ∀ v, Function.Surjective (n v)
  units : ∀ᶠ v in cofinite, ∀ x ∈ localUnits v, ∃ g ∈ L.K v, n v g = x

namespace Norms
variable (N : Norms (F := F) L)

theorem integral (v : Pl) : Set.MapsTo (N.n v) (L.K v) (localUnits v) :=
  fun x hx => compact_units v (N.ct v) (K := (L.K v).toSubgroup)
    (isCompact_iff_compactSpace.mpr (L.compact v)) x hx

def product : L.H →* Product F :=
  mapAlongMonoidHom L.G (fun v : Pl => (v.adicCompletion F)ˣ)
    (B₁ := L.K) (B₂ := localUnits) id tendsto_id N.n (Eventually.of_forall N.integral)

def ν : L.H →* Adˣ := (coordinates F).symm.toMonoidHom.comp N.product

theorem at_place (v : Pl) (x : L.H) : component v (N.ν x) = N.n v (x v) := rfl

theorem continuous : Continuous N.ν :=
  (assemble_continuous F).comp
    (mapAlong_continuous L.G (fun v : Pl => (v.adicCompletion F)ˣ)
      (A₁ := fun v => (L.K v : Set (L.G v))) (A₂ := fun v => (localUnits v : Set (v.adicCompletion F)ˣ))
      (𝓕₁ := cofinite) (𝓕₂ := cofinite) id tendsto_id (fun v => N.n v)
      (Eventually.of_forall N.integral) N.ct)

theorem onto : Function.Surjective N.ν := by
  intro x
  let y := coordinates F x
  let S := {v : Pl | y v ∈ localUnits v ∧ ∀ u ∈ localUnits v, ∃ g ∈ L.K v, N.n v g = u}
  have big : S ∈ cofinite := inter_mem y.eventually N.units
  have lift (v : Pl) : ∃ g, N.n v g = y v ∧ (v ∈ S → g ∈ L.K v) := by
    by_cases h : v ∈ S
    · obtain ⟨g,hg,eq⟩ := h.2 _ h.1
      exact ⟨g,eq,fun _ => hg⟩
    obtain ⟨g,hg⟩ := N.surj v (y v)
    exact ⟨g,hg,fun a => (h a).elim⟩
  choose g hit int using lift
  let a : L.H := RestrictedProduct.mk g (mem_of_superset big fun v h => int v h)
  refine ⟨a,(coordinates F).injective ?_⟩
  apply RestrictedProduct.ext
  exact hit

theorem support (v : Pl) (g : L.G v) : Supported v (N.ν ((L.factor v).incl g)) := by
  intro q ne
  rw [← component_val,N.at_place]
  change (N.n q ((L.factor q).proj ((L.factor v).incl g))).val = 1
  rw [L.disjoint ne,map_one,Units.val_one]

end Norms
end
end ACSP.LocalGroups
