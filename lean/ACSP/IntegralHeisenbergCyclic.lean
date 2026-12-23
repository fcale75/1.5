import ACSP.UnitPatch

/-! # Integral cyclicity for the Schrödinger action

If the additive character is nontrivial after reduction, every test
function having at least one unit value generates the integral lattice. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
set_option maxHeartbeats 1800000

variable {R : Type} [CommRing R] [IsLocalRing R]
    {χ : Multiplicative P →* Rˣ} (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))

omit [DecidableEq I] [IsLocalRing R] in
theorem integral_pair (u y : I → P) (t : P) (f : LatticeTest R (I → P)) (x : I → P) :
    (integralS lc (Sum.elim u y) t f).val x =
      (χ (.ofAdd (t + u ⬝ᵥ (x - (2:P)⁻¹ • y))) : R) * f.val (x-y) := rfl

theorem integral_cyclic (nt : ∃ t, reduce (residue R) χ (.ofAdd t) ≠ 1)
    (V : Submodule R (LatticeTest R (I → P)))
    (stable : ∀ v f, f ∈ V → integralS lc v 0 f ∈ V)
    (φ : LatticeTest R (I → P)) (mem : φ ∈ V) (a : I → P) (unit : IsUnit (φ.val a)) :
    V = ⊤ := by
  let W := V.map (latticeFunctions R (I → P)).subtype
  have sep : ∀ x y, x ≠ y → ∃ m, UnitProjection.Acts W m ∧ IsUnit (m x - m y) := by
    intro x y ne
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    obtain ⟨t,ht⟩ := nt
    let u : I → P := Pi.single i (t / (x i - y i))
    have dif : u ⬝ᵥ x - u ⬝ᵥ y = t := by
      rw [← dotProduct_sub,single_dotProduct,Pi.sub_apply,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    refine ⟨fun z => (χ (.ofAdd (u ⬝ᵥ z)) : R),
      ⟨(lc.comp Units.val).comp_continuous (continuous_const.dotProduct continuous_id),?_⟩,?_⟩
    · rintro _ ⟨f,hf,rfl⟩
      refine ⟨_,stable (Sum.elim u 0) f hf,?_⟩
      funext z
      change (integralS lc (Sum.elim u 0) 0 f).val z = _ * f.val z
      simp [integral_pair]
    · apply (residue_ne_zero_iff_isUnit _).mp
      rw [map_sub,sub_ne_zero]
      intro eq
      have e : reduce (residue R) χ (.ofAdd (u ⬝ᵥ x)) =
          reduce (residue R) χ (.ofAdd (u ⬝ᵥ y)) := Units.ext eq
      apply ht
      rw [← dif,sub_eq_add_neg,ofAdd_add,ofAdd_neg,map_mul,map_inv,e,mul_inv_cancel]
  apply top_unique
  intro f _
  have h : f.val ∈ W := by
    apply UnitProjection.patch sep f.property.1 f.property.2
    intro x _
    let g := integralS lc (Sum.elim 0 (x-a)) 0 φ
    refine ⟨g.val,⟨g,stable _ _ mem,rfl⟩,g.property.1,g.property.2,?_⟩
    simpa [g,integral_pair] using unit
  obtain ⟨g,hg,e⟩ := h
  exact (show g = f from Subtype.ext e) ▸ hg

end
end ACSP.Sp.Parameter
