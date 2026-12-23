import ACSP.HurwitzLevelUpper
import ACSP.HurwitzWitness

/-!
# The twisted simple rank forces a map onto the even module

Equivariant maps into the simple module vanish. Thus the values
of any nonzero map into the even module must include a vector
outside the simple module.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

open groupCohomology LevelCharacters
variable {A B : Rep.{0} k H}

theorem some_character (a : Twist A N) (one : finrank k (H1 A) = 1) :
    ∃ f : equivariant A N, f ≠ 0 := by
  let e := restriction a.trivial a.z a.central a.t a.ne a.scalar
  by_contra! h
  have : Subsingleton (equivariant A N) := ⟨fun x y => (h x).trans (h y).symm⟩
  rw [e.finrank_eq,Module.finrank_zero_of_subsingleton] at one
  exact zero_ne_one one

theorem no_character [FiniteDimensional k B] (b : Twist B N) (zero : finrank k (H1 B) = 0) :
    Subsingleton (equivariant B N) := by
  have := exclude_twisted b.trivial b.z b.central b.t b.ne b.scalar zero
  exact (characterDual B N).injective.subsingleton

theorem image_outside (f : equivariant A N) (ne : f ≠ 0)
    (j : B →ₗ[k] A) (inj : Function.Injective j)
    (eq : ∀ g v, A.ρ g (j v) = j (B.ρ g v)) (no : Subsingleton (equivariant B N)) :
    ∃ n, f.val n ∉ j.range := by
  by_contra! sub
  choose v hv using fun n => (LinearMap.mem_range.mp (sub n))
  have mem : v ∈ equivariant B N := by
    constructor
    · intro x y
      apply inj
      rw [map_add,hv,hv,hv,f.property.1]
    intro g n
    apply inj
    rw [← eq,hv,hv,f.property.2]
  have z : v = 0 := congrArg Subtype.val (no.elim ⟨v,mem⟩ 0)
  apply ne
  apply Subtype.ext
  funext n
  rw [← hv,z,Pi.zero_apply,map_zero]
  rfl

theorem spans_even (a : Twist A N) (one : finrank k (H1 A) = 1)
    (j : B →ₗ[k] A) (inj : Function.Injective j)
    (eq : ∀ g v, A.ρ g (j v) = j (B.ρ g v)) (no : Subsingleton (equivariant B N))
    (full : ∀ U, stable A U → (∃ u ∈ U, u ∉ j.range) → U = ⊤) :
    ∃ f : equivariant A N, Submodule.span k (Set.range f.val) = ⊤ := by
  obtain ⟨f,nf⟩ := some_character a one
  obtain ⟨n,hn⟩ := image_outside f nf j inj eq no
  refine ⟨f,full _ ?_ ⟨_,Submodule.subset_span ⟨n,rfl⟩,hn⟩⟩
  rw [← Set.image_univ]
  exact span_stable f.val f.property.2 _ (fun _ _ _ => Set.mem_univ _)

end
end ACSP.Hurwitz.LevelSpace
