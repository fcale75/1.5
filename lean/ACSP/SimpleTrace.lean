import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace

/-!
# Ordinary traces distinguish two simple modules in any characteristic

Assume the two modules are inequivalent. A rank-one projection on
the first summand, extended by zero on the second, commutes with all
module endomorphisms by Schur's lemma. Jacobson density realizes it by
one element of the algebra. Its traces are one and zero.
-/
namespace ACSP.SimpleTrace
open Module LinearMap
noncomputable section
variable {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [IsSimpleModule R M] [IsSimpleModule R N]

private theorem semisimple : IsSemisimpleModule R (M × N) := by
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  have l : IsSimpleModule R (inl R M N).range :=
    IsSimpleModule.congr (LinearEquiv.ofInjective _ inl_injective).symm
  have r : IsSimpleModule R (inr R M N).range :=
    IsSimpleModule.congr (LinearEquiv.ofInjective _ inr_injective).symm
  apply top_unique
  rintro ⟨m,n⟩ _
  have hm : (m,0) ∈ (inl R M N).range := ⟨m,rfl⟩
  have hn : (0,n) ∈ (inr R M N).range := ⟨n,rfl⟩
  have a := (le_sSup (s := {X : Submodule R (M × N) | IsSimpleModule R X})
    (a := (inl R M N).range) l) hm
  have b := (le_sSup (s := {X : Submodule R (M × N) | IsSimpleModule R X})
    (a := (inr R M N).range) r) hn
  simpa using Submodule.add_mem _ a b

private theorem zero_hom (diff : ¬Nonempty (M ≃ₗ[R] N)) (f : M →ₗ[R] N) : f = 0 :=
  f.bijective_or_eq_zero.resolve_left (fun h => diff ⟨LinearEquiv.ofBijective f h⟩)

variable {k : Type} [Field k] [Algebra k R] [Module k M] [Module k N]
    [IsScalarTower k R M] [IsScalarTower k R N] [IsAlgClosed k]
    [FiniteDimensional k M] [FiniteDimensional k N]

omit [Module k N] [IsScalarTower k R N] [FiniteDimensional k N] in
private theorem block (diff : ¬Nonempty (M ≃ₗ[R] N)) (f : End R (M × N)) :
    ∃ c : k, (∀ x, (f x).1 = c • x.1) ∧ ∀ y, (f (y,0)).2 = 0 := by
  let a := (fst R M N).comp (f.comp (inl R M N))
  obtain ⟨c,h⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 a
  rw [Algebra.algebraMap_eq_smul_one] at h
  have h₁ := zero_hom diff ((snd R M N).comp (f.comp (inl R M N)))
  have h₂ := zero_hom (R := R) (M := N) (N := M) (fun ⟨e⟩ => diff ⟨e.symm⟩)
    ((fst R M N).comp (f.comp (inr R M N)))
  refine ⟨c,?_,fun y => DFunLike.congr_fun h₁ y⟩
  rintro ⟨x,y⟩
  have e : (f (x,0)).1 = c • x := DFunLike.congr_fun h.symm x
  have g : (f (0,y)).1 = 0 := DFunLike.congr_fun h₂ y
  change (f (x,y)).1 = c • x
  rw [show (x,y) = (x,0) + (0,y) by simp,map_add,Prod.fst_add,e,g,add_zero]

theorem separate (diff : ¬Nonempty (M ≃ₗ[R] N)) (a : End k M) :
    ∃ r : R, toModuleEnd k M r = a ∧ toModuleEnd k N r = 0 := by
  classical
  let d : End k (M × N) := a.prodMap 0
  let D : End (End R (M × N)) (M × N) := {
    toFun := d
    map_add' := map_add d
    map_smul' := by
      intro f x
      obtain ⟨c,first,second⟩ := block (k := k) diff f
      change (a (f x).1, (0 : End k N) (f x).2) = f (a x.1, (0 : End k N) x.2)
      rw [first,map_smul,LinearMap.zero_apply,LinearMap.zero_apply]
      exact Prod.ext (first (a x.1,0)).symm (second (a x.1)).symm }
  have := semisimple (R := R) (M := M) (N := N)
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := k) (M := M × N)
  obtain ⟨r,hr⟩ := jacobson_density D s
  have eq : d = toModuleEnd k (M × N) r := LinearMap.ext_on hs (fun x hx => hr x hx)
  exact ⟨r,LinearMap.ext fun m => congrArg Prod.fst (DFunLike.congr_fun eq.symm (m,0)),
    LinearMap.ext fun n => congrArg Prod.snd (DFunLike.congr_fun eq.symm (0,n))⟩

theorem equivalent (tr : ∀ r : R,
    trace k M (toModuleEnd k M r) = trace k N (toModuleEnd k N r)) :
    Nonempty (M ≃ₗ[R] N) := by
  by_contra h
  have := IsSimpleModule.nontrivial R M
  let b := finBasis k M
  let i : Fin (finrank k M) := ⟨0,finrank_pos⟩
  obtain ⟨r,hr,zero⟩ := separate h ((b.coord i).smulRight (b i))
  have eq := tr r
  rw [hr,zero,trace_smulRight,map_zero] at eq
  simp at eq

end
end ACSP.SimpleTrace
