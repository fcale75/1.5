import ACSP.BallCocycles

/-!
# Extending a character from a single component

Choose a representative s(y) carrying the base point to each point
of its orbit. The element s(γy)⁻¹ γ s(y) fixes the base point.
Evaluate the given character on this element and extend by zero
on the other orbits.
-/
namespace ACSP.Picard.Sim.Ball
noncomputable section
variable {Γ Y L k : Type} [Group Γ] [MulAction Γ Y] [Group L] [Field k]

theorem extend_orbit (y₀ : Y) (u : L →* Γ) (inj : Function.Injective u)
    (stab : ∀ γ : Γ, γ • y₀ = y₀ ↔ γ ∈ u.range) (χ : Additive L →+ k) :
    ∃ c : Γ → Y → k, (∀ γ δ y, c (γ*δ) y = c γ (δ • y) + c δ y) ∧
      (∀ l, c (u l) y₀ = χ (.ofMul l)) ∧
      ∀ y, (¬∃ γ : Γ, γ • y₀ = y) → ∀ γ, c γ y = 0 := by
  classical
  let O (y : Y) := ∃ γ : Γ, γ • y₀ = y
  have base : O y₀ := ⟨1,one_smul _ _⟩
  have act (γ : Γ) (y : Y) : O (γ • y) ↔ O y := by
    constructor
    · rintro ⟨δ,h⟩
      exact ⟨γ⁻¹*δ,by rw [mul_smul,h,inv_smul_smul]⟩
    rintro ⟨δ,rfl⟩
    exact ⟨γ*δ,mul_smul _ _ _⟩
  let s (y : Y) : Γ := if y = y₀ then 1 else if h : O y then h.choose else 1
  have hs (y : Y) (hy : O y) : s y • y₀ = y := by
    by_cases e : y = y₀
    · subst y; simp [s]
    simpa only [s,ite_eq_right e,dite_eq_left hy] using hy.choose_spec
  let χ' := Function.extend u (fun a => χ (.ofMul a)) (fun _ => 0)
  have hχ (a : L) : χ' (u a) = χ (.ofMul a) := inj.extend_apply _ _ _
  have add (a b : Γ) (ha : a ∈ u.range) (hb : b ∈ u.range) : χ' (a*b) = χ' a + χ' b := by
    obtain ⟨l,rfl⟩ := ha
    obtain ⟨r,rfl⟩ := hb
    rw [← map_mul,hχ,hχ,hχ]
    exact map_add χ (.ofMul l) (.ofMul r)
  let d (γ : Γ) (y : Y) := (s (γ • y))⁻¹ * γ * s y
  have mem (γ : Γ) (y : Y) (hy : O y) : d γ y ∈ u.range := by
    apply (stab _).mp
    unfold d
    rw [mul_smul,hs _ hy,mul_smul]
    exact (inv_smul_eq_iff.mpr (hs _ ((act γ y).mpr hy)).symm)
  refine ⟨fun γ y => if O y then χ' (d γ y) else 0,?_,?_,fun y hy _ => ite_eq_right hy⟩
  · intro γ δ y
    dsimp only
    by_cases hy : O y
    · rw [ite_eq_left hy,ite_eq_left ((act δ y).mpr hy),ite_eq_left hy,
        ← add _ _ (mem γ _ ((act δ y).mpr hy)) (mem δ _ hy)]
      unfold d
      rw [mul_smul]
      congr 1
      group
    rw [ite_eq_right hy,ite_eq_right (mt (act δ y).mp hy),ite_eq_right hy,add_zero]
  intro l
  have e := (stab (u l)).mpr ⟨l,rfl⟩
  dsimp only
  rw [ite_eq_left base]
  simpa [d,e,s] using hχ l

end
end ACSP.Picard.Sim.Ball

