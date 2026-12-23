import ACSP.DepthOrbitJump

/-! # Fixed vectors in a direct sum, and additivity of the growth bound -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
open Module
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (ρ : GroupSp I P →* V ≃ₗ[k] V)

variable {U W : Submodule k V} (u : Stable ρ U) (w : Stable ρ W) (d : Disjoint U W)

include u w d in
theorem fixed_sum :
    (U ⊔ W) ⊓ fixedSpace O t ρ = (U ⊓ fixedSpace O t ρ) ⊔ (W ⊓ fixedSpace O t ρ) := by
  apply le_antisymm _ (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rintro z ⟨s,f⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp s
  have both (g) (h : Principal O t g) : ρ g x = x ∧ ρ g y = y := by
    have e := f g h
    rw [map_add] at e
    have a : ρ g x - x = y - ρ g y := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm y x]
      exact e
    have b := Submodule.disjoint_def.mp d _ (U.sub_mem (u g x hx) hx)
      (a.symm ▸ W.sub_mem hy (w g y hy) : ρ g x - x ∈ W)
    exact ⟨sub_eq_zero.mp b,(sub_eq_zero.mp (a.symm.trans b)).symm⟩
  exact Submodule.mem_sup.mpr ⟨x,⟨hx,fun g h => (both g h).1⟩,
    y,⟨hy,fun g h => (both g h).2⟩,rfl⟩

include u w d in
theorem dim_fixed_sum [FiniteDimensional k (fixedSpace O t ρ)] :
    finrank k ((U ⊔ W) ⊓ fixedSpace O t ρ : Submodule k V) =
      finrank k (U ⊓ fixedSpace O t ρ : Submodule k V) +
      finrank k (W ⊓ fixedSpace O t ρ : Submodule k V) := by
  let B := fixedSpace O t ρ
  have : FiniteDimensional k (U ⊓ B : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional k (W ⊓ B : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ B) (W ⊓ B)
  have dis : Disjoint (U ⊓ B) (W ⊓ B) := d.mono inf_le_left inf_le_left
  rw [disjoint_iff.mp dis,finrank_bot,add_zero] at h
  rw [fixed_sum ρ u w d]
  exact h

theorem growth_le (L : Submodule k V) {A B : Submodule k V}
    [FiniteDimensional k A] [FiniteDimensional k B] (h : A ≤ B) :
    finrank k A + finrank k (L ⊓ B : Submodule k V) ≤
      finrank k B + finrank k (L ⊓ A : Submodule k V) := by
  have : FiniteDimensional k (L ⊓ B : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have e := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ B) A
  rw [inf_assoc,inf_eq_right.mpr h] at e
  have b := Submodule.finrank_mono (sup_le (inf_le_right (a := L) (b := B)) h)
  omega

end
end ACSP.Sp.Parameter.Depth
