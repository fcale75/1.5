import ACSP.HilbertFactorCoordinates
import ACSP.SmoothInduction

/-! # A unipotent-invariant functional gives the usual induced representation

Apply the functional to the orbit of each vector. Irreducibility
makes the resulting map injective, even at a reducibility point
of the induction. -/
namespace ACSP.Picard.Principal
open ClassSet Weil
noncomputable section
variable {G T V Y k : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup T] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
    {π : G →* V ≃ₗ[k] V} {η : G →* Y ≃ₗ[k] Y}
    {U : Subgroup G} {τ : T →* G} {χ : T →* kˣ}

theorem embeds_of_functional (sm : Smooth π)
    (ir : ∀ S, Stable π S → S ≠ ⊥ → S = ⊤)
    (b : Y →ₗ[k] k) (nz : b ≠ 0) (u : Y ≃ₗ[k] V)
    (act : ∀ g y, u (η g y) = π g (u y))
    (unip : ∀ g ∈ U, ∀ y, b (η g y) = b y)
    (tor : ∀ t y, b (η (τ t) y) = (χ t).val * b y) :
    Embeds U τ χ π := by
  let f := b.comp u.symm.toLinearMap
  let a : V →ₗ[k] (G → k) := {
    toFun x g := f (π g x)
    map_add' x y := funext fun g => by simp
    map_smul' r x := funext fun g => by simp }
  have trans (g : G) (x : V) : a (π g x) = ClassSet.regular G k g (a x) := by
    funext h
    change f (π h (π g x)) = f (π (h*g) x)
    rw [map_mul,LinearEquiv.mul_apply]
  have mem (x : V) : a x ∈ space U τ χ := by
    constructor
    · simp only [← trans]
      exact (sm x).comp a
    intro h hh t g
    change b (u.symm (π (h * τ t * g) x)) = (χ t).val * b (u.symm (π g x))
    obtain ⟨y,hy⟩ := u.surjective (π g x)
    rw [map_mul,LinearEquiv.mul_apply,← hy,map_mul,LinearEquiv.mul_apply,← act,
      ← act,u.symm_apply_apply,u.symm_apply_apply,unip h hh,tor]
  refine ⟨a.codRestrict _ mem,?_,fun g x => Subtype.ext (trans g x)⟩
  suffices inj : Function.Injective a from fun _ _ h => inj (congrArg Subtype.val h)
  apply LinearMap.ker_eq_bot.mp
  by_contra ne
  have top := ir a.ker (by
    intro g x hx
    rw [LinearMap.mem_ker,trans,LinearMap.mem_ker.mp hx,map_zero]) ne
  apply nz
  apply LinearMap.ext
  intro y
  have eq := congrFun (LinearMap.mem_ker.mp (show u y ∈ a.ker by rw [top]; trivial)) 1
  change b (u.symm (π 1 (u y))) = 0 at eq
  simpa using eq

end
end ACSP.Picard.Principal
