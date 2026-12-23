import ACSP.HurwitzLineDefect

/-!
# A map from the dual of Y

Suppose the cocycle of y in Y generates H¹(G,V). Then every defect
cocycle with values in V is principal in Y. Subtract evaluation on
the corresponding vector of Y to obtain the required map from Y*.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

variable (r : k →ₗ[k] M) (inj : Function.Injective r) (fixed : ∀ g a, ρ g (r a) = r a)
    (q : M →ₗ[k] P) (ker : q.ker = r.range) (act : ∀ g m, q (ρ g m) = σ g (q m))
    (α : G →* Y ≃ₗ[k] Y) (j : V →ₗ[k] Y) (embed : Function.Injective j)
    (equiv : ∀ g v, α g (j v) = j (τ g v))
    (e : G → V) (gen : Generates τ e) (y : Y) (delta : ∀ g, α g y - y = j (e g))

include equiv gen delta in
theorem principal_in_even (d : G → V) (hd : One τ d) :
    ∃ x : Y, ∀ g, α g x - x = j (d g) := by
  obtain ⟨a,w,hw⟩ := gen.2.1 d hd
  refine ⟨a • y + j w,?_⟩
  intro g
  rw [map_add,map_smul,add_sub_add_comm,← smul_sub,delta,equiv,hw,diff,map_add,map_smul,
    map_sub]

include equiv in
theorem pull_restrict (g : G) (l : Dual k Y) :
    j.dualMap (pull α g l) = pull τ g (j.dualMap l) := by
  ext v
  rw [LinearMap.dualMap_apply,pull_apply,equiv,pull_apply,LinearMap.dualMap_apply]

include inj fixed ker act embed equiv gen delta in
theorem lift [FiniteDimensional k V] (onto : Function.Surjective q)
    (f : Dual k V →ₗ[k] P) (hf : Intertwines τ σ f) :
    ∃ v : Dual k Y →ₗ[k] M, Intertwines α ρ v ∧
      q.comp v = f.comp j.dualMap ∧ (q.comp v).range = f.range := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let u := s.comp f
  have eq : q.comp u = f := by unfold u; rw [← LinearMap.comp_assoc,hs,LinearMap.id_comp]
  obtain ⟨d,hd,h⟩ := defect τ ρ σ r inj fixed q ker act u (by rw [eq]; exact hf)
  obtain ⟨x,hx⟩ := principal_in_even τ α j equiv e gen y delta d hd
  let v := u.comp j.dualMap - r.comp (Dual.eval k Y x)
  have comm : q.comp v = f.comp j.dualMap := by
    have zero (a : k) : q (r a) = 0 := by
      rw [← LinearMap.mem_ker,ker]
      exact ⟨a,rfl⟩
    apply LinearMap.ext
    intro l
    change q (u (j.dualMap l) - r (l x)) = f (j.dualMap l)
    rw [map_sub,zero,sub_zero]
    exact LinearMap.congr_fun eq _
  refine ⟨v,?_,comm,?_⟩
  · intro g l
    change ρ g (u (j.dualMap (pull α g l)) - r (pull α g l x)) =
      u (j.dualMap l) - r (l x)
    rw [map_sub,fixed,pull_restrict τ α j equiv,pull_apply]
    have he := h g (j.dualMap l)
    rw [LinearMap.dualMap_apply,← hx,map_sub,map_sub] at he
    exact sub_eq_zero.mp (by rw [sub_sub_sub_comm,he,sub_self])
  rw [comm,LinearMap.range_comp,LinearMap.range_eq_top.mpr
    (LinearMap.dualMap_surjective_of_injective embed),Submodule.map_top]

end
end ACSP.Hurwitz.FixedLine
