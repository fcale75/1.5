import ACSP.HurwitzPieceInvariants
import ACSP.PrincipalAveraging

/-!
# Quotient by the invariant line of the nontrivial cubic character

The line and quotient maps in the upper bound are now the
inclusion of the invariants and the canonical projection.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

open Picard.Sim
section
variable {M : Type} [AddCommGroup M] [Module k M]
    (ρ : G →* M ≃ₗ[k] M) (U : Submodule k M) (fixed : ∀ g x, x ∈ U → ρ g x = x)

def quotientAction : G →* (M ⧸ U) ≃ₗ[k] (M ⧸ U) :=
  onClasses ρ U (fun g x h => (fixed g x h).symm ▸ h)

theorem quotient_apply (g : G) (x : M) :
    quotientAction ρ U fixed g (U.mkQ x) = U.mkQ (ρ g x) := rfl

theorem line_exists [FiniteDimensional k M] (dim : finrank k U = 1) :
    Nonempty (Line ρ (quotientAction ρ U fixed)) := by
  let e : k ≃ₗ[k] U := LinearEquiv.ofFinrankEq k ↥U (by rw [dim,finrank_self])
  refine ⟨⟨U.subtype.comp e.toLinearMap,
    U.subtype_injective.comp e.injective,fun g a => fixed g _ (e a).property,
    U.mkQ,?_,fun _ _ => rfl,U.mkQ_surjective⟩⟩
  rw [Submodule.ker_mkQ,LinearMap.range_comp,
    LinearMap.range_eq_top.mpr e.surjective,Submodule.map_top,Submodule.range_subtype]

include fixed in
theorem factor {Y : Type} [AddCommGroup Y] [Module k Y] (α : G →* Y ≃ₗ[k] Y)
    (b : M →ₗ[k] Y) (act : ∀ g m, b (ρ g m) = α g (b m)) (ker : U ≤ b.ker) :
    ∃ p : (M ⧸ U) →ₗ[k] Y, (∀ g v, p (quotientAction ρ U fixed g v) = α g (p v)) ∧
      ∀ m, p (U.mkQ m) = b m := by
  refine ⟨U.liftQ b ker,?_,fun _ => rfl⟩
  intro g v
  obtain ⟨m,rfl⟩ := U.mkQ_surjective v
  rw [quotient_apply]
  exact act g m

end

end
end ACSP.Hurwitz.LevelSpace
