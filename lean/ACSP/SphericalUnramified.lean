import ACSP.SphericalTrace

/-! # The two inducing characters are trivial on units -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Weil
noncomputable section
variable {P k A X : Type} [Field P] [Field k] [Group A] [AddCommGroup X] [Module k X]
    {U : Subgroup A} {O : Subring P} {σ : A →* X ≃ₗ[k] X} {i : GL (Fin 2) P →* A}

theorem BorelTest.unramified (T : BorelTest i σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (val : ∀ z : P, z ∈ O ∨ z⁻¹ ∈ O)
    (split : ∀ g : A, ∃ m : GL (Fin 2) P, ∃ a : A,
      g = i m * a ∧ ∀ h, Commute a (i h))
    {x : X} (nx : x ≠ 0) (fix : ∀ c, integralGL O c → σ (i c) x = x)
    (u : Pˣ) (hu : u.val ∈ O) (hv : u.inv ∈ O) : T.α u = 1 ∧ T.β u = 1 := by
  obtain ⟨a,ha,ne⟩ : ∃ a, (∀ h, Commute a (i h)) ∧ T.f (σ a x) ≠ 0 := by
    by_contra! no
    exact nx (T.separates irr val split fix no)
  have localFix (g : GL (Fin 2) P) (hg : integralGL O g) :
      σ (i g) (σ a x) = σ a x := by
    rw [← LinearEquiv.mul_apply,← map_mul,← (ha g).eq,map_mul,LinearEquiv.mul_apply,fix g hg]
  have one (g : GL (Fin 2) P) (hg : integralGL O g) (b c : Pˣ)
      (z : g.val 1 0 = 0) (e : g.val 0 0 = b.val) (d : g.val 1 1 = c.val) :
      (T.α b).val * (T.β c).val = 1 := by
    apply mul_right_cancel₀ ne
    rw [← T.upper g b c z e d,localFix g hg,one_mul]
  have int : integralGL O (dilation u) := by
    constructor <;> intro j l <;> fin_cases j <;> fin_cases l <;>
      first | exact hu | exact hv | exact O.zero_mem | exact O.one_mem
  have l := one (dilation u) int u 1 rfl rfl rfl
  have right : integralGL O (GeneralLinearGroup.scalar (Fin 2) u) := by
    constructor
    · intro j l
      fin_cases j <;> fin_cases l <;> simp [hu]
    intro j l
    change ((GeneralLinearGroup.scalar (Fin 2) u)⁻¹).val j l ∈ O
    rw [← map_inv,GeneralLinearGroup.coe_scalar]
    fin_cases j <;> fin_cases l <;> first | exact hv | exact O.zero_mem
  have z := one _ right u u (by simp) (by simp) (by simp)
  rw [map_one,Units.val_one,mul_one] at l
  rw [l,one_mul] at z
  exact ⟨Units.ext l,Units.ext z⟩

end
end ACSP.ClassSet.Neighbor
