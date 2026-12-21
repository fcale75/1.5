import ACSP.WildExtension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # A twist trivial on a normal subgroup

If a vector in an irreducible representation is fixed by H ∩ ker ν,
with H normal and ν abelian, then H acts by scalars on the entire
representation. Over an algebraically closed field their inverses
extend to a character of the target of ν.
-/
namespace ACSP.ClassSet
open Weil Module
noncomputable section
variable {G N Y K : Type} [Group G] [CommGroup N] [Field K] [AddCommGroup Y] [Module K Y]
    {π : G →* Y ≃ₗ[K] Y} {W : Submodule K Y}
    {H : Subgroup G} {ν : G →* N}
    (stable : Stable π W) (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W)

include stable irr in
theorem fixed_norm_kernel
    (normal : ∀ g d, d ∈ H → g⁻¹*d*g ∈ H)
    {v : Y} (hv : v ∈ W) (nz : v ≠ 0)
    (fix : ∀ d ∈ H, ν d = 1 → π d v = v) :
    ∀ y ∈ W, ∀ d ∈ H, ν d = 1 → π d y = y := by
  let E : Submodule K Y := {
    carrier := {y | y ∈ W ∧ ∀ d ∈ H, ν d = 1 → π d y = y}
    zero_mem' := ⟨W.zero_mem,by simp⟩
    add_mem' := by
      rintro x y ⟨hx,fx⟩ ⟨hy,fy⟩
      exact ⟨W.add_mem hx hy,fun d hd h => by rw [map_add,fx d hd h,fy d hd h]⟩
    smul_mem' := by
      rintro c x ⟨hx,fx⟩
      exact ⟨W.smul_mem c hx,fun d hd h => by rw [map_smul,fx d hd h]⟩ }
  have st : Stable π E := by
    rintro g y ⟨hy,fy⟩
    refine ⟨stable g _ hy,fun d hd h => ?_⟩
    have e := congrArg (π g) (fy _ (normal g d hd) (by
      rw [map_mul,map_mul,h,map_inv,mul_one,inv_mul_cancel]))
    rw [← LinearEquiv.mul_apply,← map_mul,← mul_assoc,mul_inv_cancel_left,
      map_mul,LinearEquiv.mul_apply] at e
    exact e
  have eq := irr E (fun _ h => h.1) st ((Submodule.ne_bot_iff _).mpr ⟨v,⟨hv,fix⟩,nz⟩)
  exact fun y hy => (show y ∈ E from eq.symm ▸ hy).2

variable [IsAlgClosed K] [FiniteDimensional K W]

include stable irr in
theorem scalar_on_submodule (ne : W ≠ ⊥) (d : G)
    (comm : ∀ g y, y ∈ W → π d (π g y) = π g (π d y)) :
    ∃ c : Kˣ, ∀ y ∈ W, π d y = c.val • y := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr ne
  let T : End K W := (π d).toLinearMap.restrict (stable d)
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have e : π d v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  have nz : v.val ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have nc : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact nz ((π d).injective (e.trans (map_zero _).symm))
  let E := W ⊓ End.eigenspace (π d).toLinearMap c
  have st : Stable π E := by
    rintro g y ⟨hy,fy⟩
    refine ⟨stable g y hy, End.mem_eigenspace_iff.mpr ?_⟩
    have ey : π d y = c • y := End.mem_eigenspace_iff.mp fy
    change π d (π g y) = c • π g y
    rw [comm g y hy,ey,map_smul]
  have eq := irr E inf_le_left st ((Submodule.ne_bot_iff _).mpr
    ⟨v.val,⟨v.property,End.mem_eigenspace_iff.mpr e⟩,nz⟩)
  exact ⟨Units.mk0 c nc,fun y hy => End.mem_eigenspace_iff.mp
    (show y ∈ E from eq.symm ▸ hy).2⟩

include stable irr in
theorem twist_of_fixed_norm_kernel
    (normal : ∀ g d, d ∈ H → g⁻¹*d*g ∈ H)
    {v : Y} (hv : v ∈ W) (nz : v ≠ 0)
    (fix : ∀ d ∈ H, ν d = 1 → π d v = v) :
    ∃ χ : N →* Kˣ, ∀ d ∈ H, ∀ y ∈ W, (χ (ν d)).val • π d y = y := by
  have ne := (Submodule.ne_bot_iff _).mpr ⟨v,hv,nz⟩
  have central (d : H) (g : G) (y : Y) (hy : y ∈ W) :
      π d.val (π g y) = π g (π d.val y) := by
    have mem := H.mul_mem (H.inv_mem d.property) (normal g d.val d.property)
    have tr : ν (d.val⁻¹ * (g⁻¹ * d.val * g)) = 1 := by
      simp only [map_mul,map_inv]
      rw [mul_comm _ (ν g),mul_inv_cancel_left,inv_mul_cancel]
    have e := fixed_norm_kernel stable irr normal hv nz fix y hy _ mem tr
    apply_fun π (g*d.val) at e
    rw [← LinearEquiv.mul_apply,← map_mul,mul_assoc g,mul_inv_cancel_left,
      ← mul_assoc g,mul_inv_cancel_left,map_mul,map_mul,
      LinearEquiv.mul_apply,LinearEquiv.mul_apply] at e
    exact e
  choose c hc using fun d : H => scalar_on_submodule stable irr ne d.val (central d)
  let ψ : H →* Kˣ := {
    toFun := c
    map_one' := by
      apply Units.ext
      apply smul_left_injective K nz
      dsimp only
      rw [← hc _ v hv,Subgroup.coe_one,map_one,Units.val_one,one_smul]
      rfl
    map_mul' := by
      intro d e
      apply Units.ext
      apply smul_left_injective K nz
      dsimp only
      rw [← hc _ v hv,Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply,hc e v hv,
        map_smul,hc d v hv,smul_smul,mul_comm,Units.val_mul] }
  have ker : (ν.comp H.subtype).ker ≤ ψ.ker := by
    intro d hd
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply smul_left_injective K nz
    change (c d).val • v = (1 : K) • v
    rw [← hc _ v hv,fix d.val d.property hd,one_smul]
  obtain ⟨δ,hδ⟩ := Hecke.extend_on_image _ _ ker
  refine ⟨δ⁻¹,fun d hd y hy => ?_⟩
  have eq : δ (ν d) = c ⟨d,hd⟩ := hδ ⟨d,hd⟩
  have e : π d y = (c ⟨d,hd⟩).val • y := hc ⟨d,hd⟩ y hy
  rw [MonoidHom.inv_apply,eq,e,smul_smul,Units.inv_mul,one_smul]

end
end ACSP.ClassSet
