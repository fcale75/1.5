import ACSP.MinimalFunctions
import Mathlib.GroupTheory.PGroup

/-!
# Fixed vectors for a normal subgroup acting through a 2-group

Take the span over the prime field of a finite orbit. The resulting
finite set has even cardinality. Its fixed points include zero and
therefore include another vector. The coefficient field need not be
a finite field.
-/
namespace ACSP.Balls
open Filter MulAction Weil Module
noncomputable section
variable {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]

private theorem fixed_point {X : Type} [Finite X] [MulAction G X]
    (pow : ∀ g : G, ∀ x : X, ∀ᶠ n : ℕ in atTop, (g ^ (2^n : ℕ)) • x = x)
    (even : 2 ∣ Nat.card X) (z : X) (hz : ∀ g : G, g • z = z) :
    ∃ x : X, x ≠ z ∧ ∀ g : G, g • x = x := by
  let p := MulAction.toPermHom G X
  have hp : IsPGroup 2 p.range := by
    rintro ⟨_,g,rfl⟩
    obtain ⟨n,hn⟩ := (eventually_all.mpr (pow g)).exists
    refine ⟨n,Subtype.ext ?_⟩
    change (p g) ^ (2^n : ℕ) = 1
    rw [← map_pow]
    exact Equiv.ext hn
  have fix : z ∈ fixedPoints p.range X := by
    apply mem_fixedPoints.mpr
    rintro ⟨_,g,rfl⟩
    exact hz g
  obtain ⟨x,hx,ne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point X even fix
  exact ⟨x,ne.symm,fun g => mem_fixedPoints.mp hx (p.rangeRestrict g)⟩

theorem fixed_vector [CharP k 2] {σ : G →* V ≃ₗ[k] V} {W : Submodule k V}
    (st : Stable σ W) (nz : W ≠ ⊥) (fin : ∀ y ∈ W, (Set.range fun g => σ g y).Finite)
    (pow : ∀ g : G, ∀ y ∈ W, ∀ᶠ n : ℕ in atTop, σ (g ^ (2^n : ℕ)) y = y) :
    ∃ y ∈ W, y ≠ 0 ∧ ∀ g : G, σ g y = y := by
  obtain ⟨b,hb,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  let _ : Algebra (ZMod 2) k := (ZMod.castHom (dvd_refl 2) k).toAlgebra
  let _ : Module (ZMod 2) V := Module.compHom V (algebraMap (ZMod 2) k)
  have : IsScalarTower (ZMod 2) k V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let A := Submodule.span (ZMod 2) (Set.range fun g => σ g b)
  have fd : FiniteDimensional (ZMod 2) A := FiniteDimensional.span_of_finite _ (fin b hb)
  have le : A ≤ W.restrictScalars (ZMod 2) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact st g b hb
  have mem : b ∈ A := Submodule.subset_span ⟨1,by simp⟩
  have : Nontrivial A := Submodule.nontrivial_iff_ne_bot.mpr
    ((Submodule.ne_bot_iff A).mpr ⟨b,mem,ne⟩)
  have : Finite A := Module.finite_of_finite (ZMod 2)
  have even : 2 ∣ Nat.card A := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    exact dvd_pow_self _ finrank_pos.ne'
  have act (g : G) (y : V) (hy : y ∈ A) : σ g y ∈ A := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l,rfl⟩ := h
      exact Submodule.subset_span ⟨g*l,by
        change σ (g*l) b = σ g (σ l b)
        rw [map_mul,LinearEquiv.mul_apply]⟩
    | zero => rw [map_zero]; exact A.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact A.add_mem ha hb
    | smul a y _ hy =>
      change σ g ((algebraMap (ZMod 2) k a) • y) ∈ A
      rw [map_smul]
      exact A.smul_mem a hy
  let _ : MulAction G A := {
    smul g x := ⟨_,act g x x.property⟩
    one_smul x := Subtype.ext (show σ 1 x = x.val by simp)
    mul_smul g h x := Subtype.ext (show σ (g*h) x = σ g (σ h x) by
      rw [map_mul,LinearEquiv.mul_apply]) }
  have eventual (g : G) (x : A) : ∀ᶠ n : ℕ in atTop, (g ^ (2^n : ℕ)) • x = x :=
    (pow g x (le x.property)).mono fun _ h => Subtype.ext h
  obtain ⟨x,nx,hx⟩ := fixed_point eventual even 0 (fun g => Subtype.ext (map_zero (σ g)))
  exact ⟨x,le x.property,fun e => nx (Subtype.ext e),fun g => congrArg Subtype.val (hx g)⟩

end
end ACSP.Balls
