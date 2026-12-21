import ACSP.InductionSatake

/-! # Comparing two local factors after a change of coefficient field

The copies of the first span the ambient space. Projection onto the
second is therefore nonzero on some copy. Irreducibility on each side
makes that restriction an isomorphism. -/
namespace ACSP.ClassSet
open Weil Detection Picard
noncomputable section
variable {A G k K X X' Y Z : Type} [Group A] [Group G] [Field k] [Field K] [TopologicalSpace A]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [Nontrivial Y]
    [AddCommGroup X'] [Module K X'] [AddCommGroup Z] [Module K Z] [Nontrivial Z]
    {v w : Factor G A} {π : A →* X ≃ₗ[k] X}
    {τ : G →* Y ≃ₗ[k] Y} {υ : G →* Z ≃ₗ[K] Z} {π' : A →* X' ≃ₗ[K] X'}

theorem IsTensorFactor.semilinear (h : IsTensorFactor v π τ) (j : IsTensorFactor w π' υ)
    {e : k ≃+* K} (M : X →ₛₗ[e.toRingHom] X') (sur : Function.Surjective M)
    (equiv : ∀ g x, M (π (v.incl g) x) = π' (w.incl g) (M x))
    (ir : ∀ U, Stable π U → U ≠ ⊥ → U = ⊤)
    (it : ∀ U, Stable τ U → U ≠ ⊥ → U = ⊤)
    (iu : ∀ U, Stable υ U → U ≠ ⊥ → U = ⊤) :
    ∃ u : Y →ₛₗ[e.toRingHom] Z, Function.Bijective u ∧ ∀ g y, u (τ g y) = υ g (u y) := by
  let _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  obtain ⟨i,_,hi,eq,_⟩ := h.summand
  obtain ⟨y,ny⟩ := exists_ne (0:Y)
  have cover : copies v π τ = ⊤ :=
    local_isotypic ir i hi.injective (fun g z => (eq g z).symm) y
      (fun z => ny (hi.injective (z.trans (map_zero i).symm)))
  obtain ⟨l,p,left,_,proj⟩ := j.summand
  obtain ⟨f,hf,nz⟩ : ∃ f : Y →ₗ[k] X, (∀ g y, f (τ g y) = π (v.incl g) (f y)) ∧
      (p.comp M).comp f ≠ 0 := by
    by_contra! no
    have sub : copies v π τ ≤ (p.comp M).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,_,he,z,rfl⟩
      exact DFunLike.congr_fun (no f he) z
    obtain ⟨z,hz⟩ := exists_ne (0:Z)
    obtain ⟨x,hx⟩ := sur (l z)
    have eq : p (M x) = 0 := sub (show x ∈ copies v π τ by rw [cover]; trivial)
    rw [hx,left] at eq
    exact hz eq
  let u := (p.comp M).comp f
  have act (g : G) (z : Y) : u (τ g z) = υ g (u z) := by
    simp only [u,LinearMap.comp_apply,hf,equiv,proj]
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
      exact ⟨τ g z,act g z⟩
    exact fun z => nz (LinearMap.range_eq_bot.mp z)
  exact ⟨u,⟨inj,onto⟩,act⟩

end
end ACSP.ClassSet

