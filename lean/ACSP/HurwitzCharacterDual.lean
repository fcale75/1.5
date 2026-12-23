import ACSP.HurwitzRestrictedRanks
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Transposing the characters of the level

Write out maps V* → Hom(N,k) in coordinates. Conjugation of n by g
moves the functional by precomposition with g. This is equivalent
to intertwining the contragredient action, with no choice of basis.
-/
namespace ACSP.Hurwitz.LevelCharacters
open Words Presentation CentralRestriction groupCohomology Module Inflation
noncomputable section

variable {k : Type} [Field k] {V : Rep.{0} k H} {N : Subgroup H} [N.Normal]

def maps (V : Rep.{0} k H) (N : Subgroup H) [N.Normal] :
    Submodule k (Dual k V →ₗ[k] N → k) where
  carrier := {u | (∀ l x y, u l (x*y) = u l x + u l y) ∧
    ∀ l g x, u l (conjugate N g x) = u ((V.ρ g).dualMap l) x}
  zero_mem' := ⟨fun _ _ _ => (zero_add _).symm,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨a,b⟩ ⟨c,d⟩
    constructor
    · intro l x y
      simp only [LinearMap.add_apply,Pi.add_apply,a,c]
      abel
    intro l g x
    simp only [LinearMap.add_apply,Pi.add_apply,b,d]
  smul_mem' := by
    rintro r u ⟨a,b⟩
    constructor
    · intro l x y
      simp only [LinearMap.smul_apply,Pi.smul_apply,a,smul_add]
    intro l g x
    simp only [LinearMap.smul_apply,Pi.smul_apply,b]

def transpose (V : Rep.{0} k H) (N : Subgroup H) [N.Normal] :
    equivariant V N →ₗ[k] maps V N where
  toFun f := ⟨LinearMap.pi (fun n => Dual.eval k V (f.val n)),by
    constructor
    · intro l x y
      change l (f.val (x*y)) = l (f.val x) + l (f.val y)
      rw [f.property.1,map_add]
    intro l g x
    exact congrArg l (f.property.2 g x)⟩
  map_add' f h := by
    apply Subtype.ext
    apply LinearMap.ext
    intro l
    funext n
    exact map_add l (f.val n) (h.val n)
  map_smul' r f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro l
    funext n
    exact map_smul l r (f.val n)

theorem transpose_apply (f : equivariant V N) (l : Dual k V) (n : N) :
    (transpose V N f).val l n = l (f.val n) := rfl

variable [FiniteDimensional k V]

theorem transpose_bijective : Function.Bijective (transpose V N) := by
  constructor
  · intro f h e
    apply Subtype.ext
    funext n
    apply (evalEquiv k V).injective
    apply LinearMap.ext
    intro l
    exact congrArg (fun u : maps V N => u.val l n) e
  intro u
  let f (n : N) := (evalEquiv k V).symm ((LinearMap.proj n).comp u.val)
  have pair (n : N) (l : Dual k V) : l (f n) = u.val l n := by
    change evalEquiv k V (f n) l = _
    unfold f
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have mem : f ∈ equivariant V N := by
    constructor
    · intro x y
      apply (evalEquiv k V).injective
      apply LinearMap.ext
      intro l
      change l (f (x*y)) = l (f x + f y)
      rw [map_add,pair,pair,pair,u.property.1]
    intro g x
    apply (evalEquiv k V).injective
    apply LinearMap.ext
    intro l
    change l (f (conjugate N g x)) = (V.ρ g).dualMap l (f x)
    rw [pair,pair,u.property.2]
  exact ⟨⟨f,mem⟩,Subtype.ext (LinearMap.ext fun l => funext fun n => pair n l)⟩

def characterDual (V : Rep.{0} k H) (N : Subgroup H) [N.Normal] [FiniteDimensional k V] :
    equivariant V N ≃ₗ[k] maps V N :=
  LinearEquiv.ofBijective _ transpose_bijective

theorem no_maps (zero : Subsingleton (equivariant V N)) :
    Subsingleton (maps V N) :=
  (characterDual V N).symm.injective.subsingleton

theorem unique_image (one : finrank k (equivariant V N) = 1)
    (u v : maps V N) (hu : u ≠ 0) (hv : v ≠ 0) :
    u.val.range = v.val.range := by
  rw [(characterDual V N).finrank_eq] at one
  suffices sub : ∀ a b : maps V N, b ≠ 0 → a.val.range ≤ b.val.range from
    le_antisymm (sub u v hv) (sub v u hu)
  intro a b hb
  have span := (finrank_eq_one_iff_of_nonzero b hb).mp one
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp (show a ∈ k ∙ b by rw [span]; trivial)
  rintro _ ⟨l,rfl⟩
  exact ⟨r • l,map_smul b.val r l⟩

end
end ACSP.Hurwitz.LevelCharacters
