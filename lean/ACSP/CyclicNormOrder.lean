import ACSP.RegularHerbrand
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! # Cyclic norm index and the regular representation

For a cyclic field extension, Hilbert 90 identifies the norm-one
elements with the differences. A regular representation and one
trivial integral summand therefore suffice to compute the norm index.
-/
namespace ACSP.LocalIndex
open Herbrand
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {g : L ≃ₐ[K] L}
local notation "G" => L ≃ₐ[K] L
local notation "Z" => Multiplicative ℤ

def inc (K L : Type) [Field K] [Field L] [Algebra K L] : Kˣ →* Lˣ :=
  Units.map (algebraMap K L).toMonoidHom

def act (a : G) : Lˣ →* Lˣ := Units.map a.toRingEquiv.toMonoidHom

def fieldDiff (a : G) : Lˣ →* Lˣ := MonoidHom.id _ / act a

def fieldNorm (K L : Type) [Field K] [Field L] [Algebra K L] : Lˣ →* Lˣ :=
  (inc K L).comp (Units.map (Algebra.norm K))

omit [FiniteDimensional K L] [IsGalois K L] in
theorem inc_injective : Function.Injective (inc K L) :=
  Units.map_injective (algebraMap K L).injective

theorem fixed (gen : ∀ a, a ∈ Subgroup.zpowers g) : (fieldDiff g).ker = (inc K L).range := by
  ext x
  have mem : x ∈ (fieldDiff g).ker ↔ g x.val = x.val := by
    rw [MonoidHom.mem_ker,fieldDiff,MonoidHom.div_apply,div_eq_one,eq_comm]
    exact Units.ext_iff
  rw [mem]
  constructor
  · intro hx
    have all (a : G) : a x.val = x.val := by
      obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
        ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (gen a))
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ']
        exact (congrArg g ih).trans hx
    obtain ⟨b,hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) _).mpr all
    exact ⟨Units.mk0 b (fun h => x.ne_zero (hb.symm.trans (h ▸ map_zero _))),Units.ext hb⟩
  rintro ⟨a,rfl⟩
  exact g.commutes a.val

theorem fieldNorm_prod (x : Lˣ) : fieldNorm K L x = ∏ a : G, act a x := by
  apply Units.ext
  rw [Units.coe_prod]
  exact Algebra.norm_eq_prod_automorphisms K x.val

theorem field_order (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    order (fieldNorm K L) (fieldDiff g) = (Units.map (Algebra.norm K (S := L))).range.index := by
  rw [order,fieldNorm,← MonoidHom.map_range,fixed gen,← Subgroup.map_top (inc K L),
    Subgroup.relIndex_map_map_of_injective _ _ inc_injective,Subgroup.relIndex_top_right]

theorem exact_field [IsCyclic (L ≃ₐ[K] L)] (gen : ∀ a, a ∈ Subgroup.zpowers g) :
    (fieldDiff g).range = (fieldNorm K L).ker := by
  have mem (x : Lˣ) : x ∈ (fieldNorm K L).ker ↔ Algebra.norm K x.val = 1 := by
    rw [MonoidHom.mem_ker,fieldNorm,MonoidHom.comp_apply,← map_one (inc K L),
      inc_injective.eq_iff]
    exact Units.ext_iff
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    apply (mem _).mpr
    change Algebra.norm K (x / act g x).val = 1
    rw [Units.val_div_eq_div_val,div_eq_mul_inv,map_mul,Algebra.norm_inv,← div_eq_mul_inv]
    change Algebra.norm K x.val / Algebra.norm K (g x.val) = 1
    rw [Algebra.norm_eq_of_algEquiv,div_self (Algebra.norm_ne_zero_iff.mpr x.ne_zero)]
  intro x hx
  obtain ⟨y,hy⟩ := groupCohomology.exists_div_of_norm_eq_one gen ((mem x).mp hx)
  exact ⟨y,Units.ext ((Units.val_div_eq_div_val _ _).trans hy)⟩

local notation "V" A:max => ((L ≃ₐ[K] L) → A)
theorem index_of_regular [IsCyclic (L ≃ₐ[K] L)] {A : Type} [CommGroup A]
    (i : (V A) × Z →* Lˣ) (inj : Function.Injective i) [i.range.FiniteIndex]
    (equiv : ∀ (g : G) (x : V A) (z : Z), i ((fun a => x (g⁻¹*a)),z) = act g (i (x,z))) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α := (L ≃ₐ[K] L))
  let d := Module.finrank K L
  let N := (regNorm (L ≃ₐ[K] L) A).prodMap (powMonoidHom d : Z →* Z)
  let D := (regDiff A g).prodMap (1 : Z →* Z)
  have cn (x) : i (N x) = fieldNorm K L (i x) := by
    rcases x with ⟨u,z⟩
    have prod : N (u,z) = ∏ a : G, ((fun y => u (a⁻¹*y)),z) := by
      apply Prod.ext
      · rw [Prod.fst_prod]
        exact regNorm_eq u
      rw [Prod.snd_prod,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank]
      rfl
    rw [prod,map_prod,fieldNorm_prod]
    exact Finset.prod_congr rfl fun a _ => equiv a _ _
  have cd (x) : i (D x) = fieldDiff g (i x) := by
    rcases x with ⟨u,z⟩
    have eq : D (u,z) = (u,z) / ((fun a => u (g⁻¹*a)),z) := Prod.ext rfl (div_self' z).symm
    rw [eq,map_div,equiv]
    rfl
  have ex : (fieldNorm K L).range ≤ (fieldDiff g).ker := by
    rw [fixed gen]
    rintro _ ⟨x,rfl⟩
    exact ⟨Units.map (Algebra.norm K) x,rfl⟩
  have h := invariant i inj cn cd ex (exact_field gen).le
  have one : order (fieldDiff g) (fieldNorm K L) = 1 := by
    rw [order,exact_field gen,Subgroup.relIndex_self]
  unfold D N at h
  rwa [field_order gen,one,trivial_zero,trivial_one _ _ (Module.finrank_pos (R := K) (M := L)).ne',
    reg_zero A gen,reg_one A gen,one_mul,mul_one,mul_one] at h

end
end ACSP.LocalIndex
