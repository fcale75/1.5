import ACSP.HurwitzExcludedCopies

/-!
# Lifting a map out of a dual module modulo a fixed line

The failure of a linear lift to respect the action takes values in
the fixed line. As a function of a dual vector it is evaluation on
a vector of the original module. These vectors form a cocycle.
-/
namespace ACSP.Hurwitz.FixedLine
open Module ProductCohomology Inflation
noncomputable section
variable {G k V M P Y : Type} [Group G] [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [AddCommGroup P] [Module k P] [AddCommGroup Y] [Module k Y]
    (τ : G →* V ≃ₗ[k] V) (ρ : G →* M ≃ₗ[k] M) (σ : G →* P ≃ₗ[k] P)

def pull (g : G) : Dual k V →ₗ[k] Dual k V := (τ g).toLinearMap.dualMap

theorem pull_apply (g : G) (l : Dual k V) (x : V) :
    pull τ g l x = l (τ g x) := rfl

theorem pull_mul (g h : G) (l : Dual k V) :
    pull τ (g*h) l = pull τ h (pull τ g l) := by
  ext x
  rw [pull_apply,map_mul,LinearEquiv.mul_apply,pull_apply,pull_apply]

def Intertwines (u : Dual k V →ₗ[k] M) : Prop :=
  ∀ g l, ρ g (u (pull τ g l)) = u l

variable (r : k →ₗ[k] M) (inj : Function.Injective r) (fixed : ∀ g a, ρ g (r a) = r a)
    (q : M →ₗ[k] P) (ker : q.ker = r.range) (act : ∀ g m, q (ρ g m) = σ g (q m))

include inj fixed ker act in
theorem defect [FiniteDimensional k V] (u : Dual k V →ₗ[k] M)
    (eq : Intertwines τ σ (q.comp u)) :
    ∃ d, One τ d ∧ ∀ g l, ρ g (u (pull τ g l)) - u l = r (l (d g)) := by
  obtain ⟨s,hs⟩ := r.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let D (g : G) := (ρ g).toLinearMap.comp (u.comp (pull τ g)) - u
  let d (g : G) := (evalEquiv k V).symm (s.comp (D g))
  have e (g : G) (l : Dual k V) : ρ g (u (pull τ g l)) - u l = r (l (d g)) := by
    have im : D g l ∈ r.range := by
      rw [← ker,LinearMap.mem_ker]
      change q (ρ g (u (pull τ g l)) - u l) = 0
      rw [map_sub,act,sub_eq_zero]
      exact eq g l
    change D g l = r (evalEquiv k V (d g) l)
    unfold d
    rw [LinearEquiv.apply_symm_apply,LinearMap.comp_apply]
    obtain ⟨x,hx⟩ := im
    rw [← hx,← LinearMap.comp_apply s r,hs]
    rfl
  refine ⟨d,?_,e⟩
  intro g h
  apply (evalEquiv k V).injective
  apply LinearMap.ext
  intro l
  apply inj
  change r (l (d (g*h))) = r (l (d g + τ g (d h)))
  rw [map_add,map_add,← e,← e,← pull_apply τ g,← e,map_mul,LinearEquiv.mul_apply,pull_mul]
  have a := congrArg (ρ g) (e h (pull τ g l))
  rw [map_sub,fixed] at a
  rw [e h (pull τ g l),← a]
  abel

end
end ACSP.Hurwitz.FixedLine
