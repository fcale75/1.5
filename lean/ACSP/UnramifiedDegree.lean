import ACSP.ResidueCharacter
import ACSP.WeilVanishing

/-! # Characters trivial on inertia

A character factoring through the degree map has the form u to the
degree. Divisibility allows extension from the image of the degree map
and avoids choosing a lift of Frobenius. -/
namespace ACSP.Picard.Sim
open LocalInertia FiniteIdeles
noncomputable section
variable {k G : Type} [Field k] [IsAlgClosed k] [Group G]

theorem degree_character (d : G →* Multiplicative ℤ) (f : G →* kˣ)
    (h : d.ker ≤ f.ker) : ∃ u : kˣ, ∀ g, f g = u ^ (d g).toAdd := by
  let e := QuotientGroup.quotientKerEquivRange d
  let v := (QuotientGroup.lift d.ker f h).comp e.symm.toMonoidHom
  let i := d.range.subtype.toAdditive.toIntLinearMap
  have inj : Function.Injective i := fun _ _ eq =>
    Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul eq))
  have := divisible_units k
  obtain ⟨a,ha⟩ := Module.Injective.out i inj v.toAdditive.toIntLinearMap
  let ψ : Multiplicative ℤ →* kˣ := a.toAddMonoidHom.toMultiplicative
  refine ⟨ψ (Multiplicative.ofAdd 1),fun g => ?_⟩
  rw [← map_zpow,show (Multiplicative.ofAdd (1:ℤ)) ^ (d g).toAdd = d g from
    by apply Multiplicative.toAdd.injective; simp]
  have r : ψ (d g) = v (e (g : G ⧸ d.ker)) :=
    congrArg Additive.toMul (ha (Additive.ofMul (e (g : G ⧸ d.ker))))
  rw [r]
  change f g = QuotientGroup.lift d.ker f h (e.symm (e (g : G ⧸ d.ker)))
  rw [e.symm_apply_apply,QuotientGroup.lift_mk]

theorem unramified_quotient {t : ℕ} [Fact t.Prime]
    (f g : weil t →* kˣ) (h : ∀ w : weil t, w.val.2 = 1 → f w = g w) :
    ∃ u : kˣ, ∀ w, f w = unramifiedTwist t u w * g w := by
  let d := (MonoidHom.snd (Galois ℚ_[t]) (Multiplicative ℤ)).comp (weil t).subtype
  have sub : d.ker ≤ (f / g).ker := by
    intro w hw
    exact MonoidHom.mem_ker.mpr (div_eq_one.mpr (h w (MonoidHom.mem_ker.mp hw)))
  obtain ⟨u,hu⟩ := degree_character d _ sub
  exact ⟨u,fun w => (div_eq_iff_eq_mul).mp (hu w)⟩

end
end ACSP.Picard.Sim
