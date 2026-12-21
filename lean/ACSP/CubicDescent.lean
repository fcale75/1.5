import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # Binary characters from one twisted cocycle

Suppose the values of an additive map on a group span a vector
space over k. If conjugation multiplies the values by a scalar
outside the prime field, each basis element gives two independent
binary characters. To work modulo a chosen space of characters,
take basis vectors from values on their common kernel.
-/
namespace ACSP.CubicDescent
open Module
noncomputable section
abbrev F := ZMod 2
abbrev Characters (N : Type) [Group N] := Additive N →+ F
variable {k V N : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Group N]

theorem scalar_pair (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (a b : F)
    (h : ZMod.castHom (dvd_refl 2) k a * t + ZMod.castHom (dvd_refl 2) k b = 0) :
    a = 0 ∧ b = 0 := by
  have casesF : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases casesF a with rfl | rfl <;> rcases casesF b with rfl | rfl <;>
    simp_all
  exact ne (by simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h)

omit [CharP k 2] [Module k V] in
theorem interpolate [Module F V] {ι : Type} {v : ι → V}
    (h : LinearIndependent F v) (y : ι → F) :
    ∃ l : V →ₗ[F] F, ∀ i, l (v i) = y i := by
  obtain ⟨l,hl⟩ := ((Finsupp.linearCombination F y).comp h.repr).exists_extend
  refine ⟨l,fun i => ?_⟩
  let w : Submodule.span F (Set.range v) := ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
  change (l.comp (Submodule.span F (Set.range v)).subtype) w = _
  rw [hl,LinearMap.comp_apply,h.repr_eq_single i w rfl,Finsupp.linearCombination_single,one_smul]

theorem bound [FiniteDimensional k V] (c : N → V) (add : ∀ x y, c (x*y) = c x + c y)
    (C : Submodule F (Characters N)) [FiniteDimensional F (Characters N ⧸ C)]
    (s : Set N) (zero : ∀ f ∈ C, ∀ x ∈ s, f (.ofMul x) = 0)
    (t : k) (nz : t ≠ 0) (ne : t ≠ 1) (mul : ∀ x ∈ s, ∃ y ∈ s, c y = t • c x) :
    2 * finrank k (Submodule.span k (c '' s)) ≤ finrank F (Characters N ⧸ C) := by
  classical
  let : Module F V := Module.compHom V (ZMod.castHom (dvd_refl 2) k)
  obtain ⟨b,sub,eq,ind⟩ := exists_linearIndependent k (c '' s)
  have : Finite b := ind.finite
  let : Fintype b := Fintype.ofFinite b
  have pairs (i : b) : ∃ x ∈ s, ∃ y ∈ s, c x = i.val ∧ c y = t • i.val := by
    obtain ⟨x,hx,e⟩ := sub i.property
    obtain ⟨y,hy,d⟩ := mul x hx
    exact ⟨x,hx,y,hy,e,by rw [d,e]⟩
  choose x hx y hy ex ey using pairs
  let w (i : b × Bool) : N := if i.2 then y i.1 else x i.1
  have hw (i : b × Bool) : w i ∈ s := by unfold w; split <;> [apply hy; apply hx]
  have lin : LinearIndependent F (c ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let a := ZMod.castHom (dvd_refl 2) k
    rw [Fintype.sum_prod_type] at hg
    simp only [Fintype.sum_bool, Function.comp_apply, w, Bool.false_eq_true,
      ↓reduceIte, ex, ey] at hg
    change ∑ i : b, (a (g (i,true)) • t • i.val + a (g (i,false)) • i.val) = 0 at hg
    simp only [smul_smul, ← add_smul] at hg
    have z := Fintype.linearIndependent_iff.mp ind
      (fun i : b => a (g (i,true)) * t + a (g (i,false))) hg
    rintro ⟨i,(_|_)⟩
    · exact (scalar_pair t nz ne _ _ (z i)).2
    exact (scalar_pair t nz ne _ _ (z i)).1
  let ev : Characters N →ₗ[F] (b × Bool → F) :=
    { toFun := fun f i => f (.ofMul (w i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hC : C ≤ ev.ker := fun f hf => LinearMap.mem_ker.mpr (funext fun i => zero f hf _ (hw i))
  have sur : Function.Surjective (C.liftQ ev hC) := by
    intro r
    obtain ⟨l,hl⟩ := interpolate lin r
    let f : Characters N :=
      { toFun := fun a => l (c a.toMul)
        map_zero' := by
          have e := add 1 1
          rw [one_mul] at e
          have o : c 1 = 0 := (add_left_cancel ((add_zero _).trans e)).symm
          change l (c 1) = 0
          rw [o,map_zero]
        map_add' := fun a b => by
          change l (c (a.toMul * b.toMul)) = _
          rw [add,map_add] }
    exact ⟨Submodule.Quotient.mk f,funext hl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective sur
  rw [finrank_pi,Fintype.card_prod,Fintype.card_bool,mul_comm] at h
  have r : Set.range (Subtype.val : b → V) = b := by ext; simp
  have d := finrank_span_eq_card ind
  rw [r, eq] at d
  rw [d]
  exact h

end
end ACSP.CubicDescent
