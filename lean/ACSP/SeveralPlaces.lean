import ACSP.PrescribedShear

/-!
# Simultaneous prescription at a finite set of places

Every new projection preserves earlier characters and integral
invariance at the places that have yet to be treated. Since the new
character is nontrivial, the next step again starts with a
nonconstant function.
-/
namespace ACSP.Balls
open ClassSet Sp.Line
noncomputable section
variable {T k J : Type} [Field k] [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    {Δ : Subgroup T} {W : Submodule k (T → k)}

theorem several (v : J → OddPlace T k Δ) (m : J → ℕ)
    (comm : ∀ i j, i ≠ j → ∀ g h, Commute ((v i).i g) ((v j).i h))
    (R : Subgroup T) (inside : ∀ j g, (v j).i g ∈ R)
    (le : W ≤ functions k Δ) (var : ∃ y ∈ W, Varies y)
    (fixed : ∀ j, (v j).Spherical W.subtype)
    (S : Finset J) :
    ∃ A ∈ operators R W, (∃ y, Varies (A y)) ∧
      (∀ j ∉ S, (v j).Spherical A) ∧
      ∀ j ∈ S, ∃ a, a ≠ 0 ∧ (v j).Upper (m j) a A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy,h⟩ := var
    exact ⟨W.subtype,operators_one R W,⟨⟨y,hy⟩,h⟩,fun j _ => fixed j,by simp⟩
  | @insert j S fresh ih =>
    obtain ⟨A,op,nonconst,sph,old⟩ := ih
    obtain ⟨a,na,B,mem,nz,eq⟩ := (v j).prescribe (m j)
      (operators_automorphic op le) nonconst (sph j fresh)
    refine ⟨B,?_,(v j).upper_nonconstant _ nz na eq,?_,?_⟩
    · apply (show orbit ((post W).comp (v j).i) A ≤ operators R W from ?_) mem
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact operators_post op (inside j g)
    · intro l away g hg
      rw [Finset.mem_insert,not_or] at away
      have e : post W ((v l).i g) A = (1:k) • A := by rw [sph l away.2 g hg,one_smul]
      simpa only [one_smul] using orbit_preserves mem (comm l j away.1 g) e
    · intro l hl
      by_cases h : l = j
      · subst l
        exact ⟨a,na,eq⟩
      obtain ⟨c,nc,ec⟩ := old l ((Finset.mem_insert.mp hl).resolve_left h)
      exact ⟨c,nc,fun X g hg => orbit_preserves mem (comm l j h g) (ec X g hg)⟩

theorem all_places [Finite J] (v : J → OddPlace T k Δ) (m : J → ℕ)
    (comm : ∀ i j, i ≠ j → ∀ g h, Commute ((v i).i g) ((v j).i h))
    (R : Subgroup T) (inside : ∀ j g, (v j).i g ∈ R)
    (le : W ≤ functions k Δ) (var : ∃ y ∈ W, Varies y)
    (fixed : ∀ j, (v j).Spherical W.subtype) :
    ∃ A ∈ operators R W, A ≠ 0 ∧ ∀ j, ∃ a, a ≠ 0 ∧ (v j).Upper (m j) a A := by
  let _ := Fintype.ofFinite J
  obtain ⟨A,op,⟨y,x,t,ne⟩,_,eq⟩ := several v m comm R inside le var fixed Finset.univ
  exact ⟨A,op,fun h => ne (by rw [h]; rfl),fun j => eq j (Finset.mem_univ _)⟩

end
end ACSP.Balls
