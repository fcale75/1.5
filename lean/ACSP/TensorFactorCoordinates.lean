import ACSP.TensorFactorRigidity

/-! # Comparing local factors through a change of local coordinates -/
namespace ACSP.ClassSet
open Weil Detection Picard
noncomputable section
variable {A G H k X Y Z : Type} [Group H] [Group A] [Group G] [Field k] [TopologicalSpace A]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [Nontrivial Y]
    [AddCommGroup Z] [Module k Z] [Nontrivial Z]
    {v : Factor G A} {π : A →* X ≃ₗ[k] X}
    {τ : G →* Y ≃ₗ[k] Y} {w : Factor H A} {υ : H →* Z ≃ₗ[k] Z}

theorem IsTensorFactor.equivalent_along (h : IsTensorFactor v π τ) (j : IsTensorFactor w π υ)
    (e : G ≃* H) (he : ∀ g, v.incl g = w.incl (e g))
    (ir : ∀ U, Stable π U → U ≠ ⊥ → U = ⊤)
    (it : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (iu : ∀ U, Stable υ U → U ≠ ⊥ → U = ⊤) :
    ∃ u : Y ≃ₗ[k] Z, ∀ g y, u (τ g y) = υ (e g) (u y) := by
  obtain ⟨i,_,hi,eq,_⟩ := h.summand
  obtain ⟨y,ny⟩ := exists_ne (0:Y)
  have cover : copies v π τ = ⊤ :=
    local_isotypic ir i hi.injective (fun g z => (eq g z).symm) y
      (fun z => ny (hi.injective (z.trans (map_zero i).symm)))
  obtain ⟨l,p,left,_,proj⟩ := j.summand
  obtain ⟨f,hf,nz⟩ : ∃ f : Y →ₗ[k] X, (∀ g y, f (τ g y) = π (v.incl g) (f y)) ∧
      p.comp f ≠ 0 := by
    by_contra! no
    have sub : copies v π τ ≤ p.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,_,he,z,rfl⟩
      exact DFunLike.congr_fun (no f he) z
    obtain ⟨z,hz⟩ := exists_ne (0:Z)
    exact hz ((left z).symm.trans (sub (show l z ∈ copies v π τ by rw [cover]; trivial)))
  let u := p.comp f
  have act (g : G) (z : Y) : u (τ g z) = υ (e g) (u z) := by
    simp only [u,LinearMap.comp_apply,hf,he,proj]
  have inj : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    by_contra ne
    have top := it u.ker (by
      intro g z hz
      rw [LinearMap.mem_ker,act,LinearMap.mem_ker.mp hz,map_zero]) ne
    exact nz (LinearMap.ker_eq_top.mp top)
  have onto : Function.Surjective u := by
    apply LinearMap.range_eq_top.mp
    apply iu
    · rintro g _ ⟨z,rfl⟩
      obtain ⟨a,rfl⟩ := e.surjective g
      exact ⟨τ a z,act a z⟩
    exact fun z => nz (LinearMap.range_eq_bot.mp z)
  exact ⟨LinearEquiv.ofBijective u ⟨inj,onto⟩,act⟩

end
end ACSP.ClassSet

