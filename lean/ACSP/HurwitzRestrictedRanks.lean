import ACSP.HurwitzExtendCharacter
import ACSP.HurwitzEvaluationKernel

/-!
# Equivariant characters at the two small levels

For the trivial twist we extend the character with values in S,
then include S in Y. It suffices that Y has full relation rank.
For either nontrivial twist we can read off the dimension directly
from the relation rank on the target.
-/
namespace ACSP.Hurwitz.LevelCharacters
open Words Presentation CentralRestriction groupCohomology Module Inflation
noncomputable section

variable {k : Type} [Field k] {V : Rep.{0} k H} {N : Subgroup H} [N.Normal]

omit [N.Normal] in
theorem zero_restriction (all : Function.Surjective (cob V))
    (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v) (c : cocycles₁ V) (n : N) :
    c n.val = 0 := by
  have mem : evaluate V c ∈ (stack V).ker := by
    rw [stack_kernel,← range_evaluate]
    exact ⟨c,rfl⟩
  obtain ⟨y,hy⟩ := all ⟨_,mem⟩
  have h : principal V y = c := evaluate_injective V (congrArg Subtype.val hy)
  rw [← h]
  change V.ρ n.val y - y = _
  rw [triv,sub_self]

theorem untwisted {Q S : Type} [Group Q] [AddCommGroup S] [Module k S]
    (p : H →* Q) (onto : Function.Surjective p) (τ : Q →* S ≃ₗ[k] S)
    (inf : InjectiveTwo τ p) (j : S →ₗ[k] V) (inj : Function.Injective j)
    (act : ∀ g x, j (τ (p g) x) = V.ρ g (j x))
    (triv : ∀ n : p.ker, ∀ v : V, V.ρ n.val v = v)
    {m : ℕ} (b : Basis (Fin m) k V)
    (free : ∀ v : V, V.ρ A v = v → V.ρ B v = v → v = 0)
    (rank : (matrix V b).rank = m)
    (f : p.ker → S) (add : ∀ x y, f (x*y) = f x + f y)
    (eq : ∀ g n, f (conjugate p.ker g n) = τ (p g) (f n)) :
    ∀ n, f n = 0 := by
  obtain ⟨c,hc,r⟩ := extend_character τ p onto inf f add eq
  let d : cocycles₁ V := ⟨j ∘ c,(mem_cocycles₁_iff _).mpr (by
    intro g h
    simp only [Function.comp_apply,hc g h,MonoidHom.comp_apply,map_add,act,add_comm])⟩
  intro n
  apply inj
  rw [map_zero,← r]
  exact zero_restriction (Subspace.cob_onto b free rank) triv d n

variable (triv : ∀ n : N, ∀ v : V, V.ρ n.val v = v)
    (z : H) (central : ∀ g, z*g*z⁻¹*g⁻¹ ∈ N)
    (t : k) (ne : t ≠ 1) (scalar : ∀ v : V, V.ρ z v = t • v)
    {m : ℕ} (b : Basis (Fin m) k V)
    (free : ∀ v : V, V.ρ A v = v → V.ρ B v = v → v = 0)

include triv central ne scalar free in
theorem twisted :
    finrank k (equivariant V N) + (matrix V b).rank = m := by
  rw [← (restriction triv z central t ne scalar).finrank_eq,rank_formula V b free,
    Fintype.card_fin]

include triv central ne scalar free in
theorem twisted_zero (rank : (matrix V b).rank = m) :
    Subsingleton (equivariant V N) := by
  refine ⟨fun f g => Subtype.ext (funext fun n => ?_)⟩
  have all := Subspace.cob_onto b free rank
  rw [← extend_apply z central t ne scalar f,← extend_apply z central t ne scalar g,
    zero_restriction all triv,zero_restriction all triv]

end
end ACSP.Hurwitz.LevelCharacters
