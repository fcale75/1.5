import ACSP.EvaluationPlane

/-! # The comparison maps on the evaluation sequences in odd characteristic -/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}
variable {M' Z' : Type} [AddCommGroup M'] [Module k M'] [AddCommGroup Z'] [Module k Z']
    {D' : Evaluation k M' Z'}

structure Comparison (D : Evaluation k M Z) (D' : Evaluation k M' Z') where
  mid : M →ₗ[k] M'
  fibre : k
  ne : fibre ≠ 0
  base : ∀ b, mid (D.ι b) = D'.ι (fibre*b)
  right : Z →ₗ[k] Z'
  full : Function.Bijective right
  over : ∀ w, D'.π (mid w) = right (D.π w)

theorem Comparison.bijective (f : Comparison D D') : Function.Bijective f.mid := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have m : x ∈ D.π.ker := LinearMap.mem_ker.mpr (f.full.1 (by
      rw [← f.over,hx,map_zero,map_zero]))
    rw [D.exact] at m
    obtain ⟨b,rfl⟩ := m
    rw [f.base] at hx
    have eq : f.fibre*b = 0 := D'.inj (hx.trans (map_zero _).symm)
    rw [(mul_eq_zero.mp eq).resolve_left f.ne,map_zero]
  intro y
  obtain ⟨z,hz⟩ := f.full.2 (D'.π y)
  obtain ⟨x,hx⟩ := D.surj z
  have m : y - f.mid x ∈ D'.π.ker := by
    rw [LinearMap.mem_ker,map_sub,f.over,hx,hz,sub_self]
  rw [D'.exact] at m
  obtain ⟨b,hb⟩ := m
  exact ⟨D.ι (b / f.fibre) + x,by
    rw [map_add,f.base,mul_div_cancel₀ _ f.ne,hb,sub_add_cancel]⟩

def Comparison.equiv (f : Comparison D D') : M ≃ₗ[k] M' :=
  LinearEquiv.ofBijective f.mid f.bijective

theorem section_bijective (D : Evaluation k M Z) (line : Z →ₗ[k] k)
    (one : Function.Injective line) (b : (k × k) →ₗ[k] M) (inj : Function.Injective b) :
    Function.Bijective b := by
  let t := (Action.retract D).prod (line.comp D.π)
  have it : Function.Injective t := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h : line (D.π x) = 0 := congrArg Prod.snd hx
    have m : x ∈ D.π.ker := LinearMap.mem_ker.mpr (one (h.trans (map_zero _).symm))
    rw [D.exact] at m
    obtain ⟨a,rfl⟩ := m
    have u : Action.retract D (D.ι a) = 0 := congrArg Prod.fst hx
    rw [Action.retracted] at u
    rw [u,map_zero]
  have sur : Function.Surjective (t.comp b) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (it.comp inj)
  exact ⟨inj,fun y => by
    obtain ⟨x,hx⟩ := sur (t y)
    exact ⟨x,it hx⟩⟩

end
end ACSP.Arithmetic.Dihedral
