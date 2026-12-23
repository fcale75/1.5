import ACSP.CoverComplexInsert

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) (M : X.Modules)

def away (x : family p W M) (i : ι) : Prop :=
  ∀ J (U : X.Opens) (a : U ≤ patch W J), U ≤ W i → entry p W M x J a = 0

variable {p W M} {i : ι} {x y : family p W M}

theorem away.differential (h : away p W M x i) : away p W M (diff p W M x) i := by
  intro J U a b
  rw [entry_diff]
  exact Finset.sum_eq_zero fun _ _ => h _ _ _ b

omit [DecidableEq ι] in
theorem away.sub (h : away p W M x i) (g : away p W M y i) : away p W M (x-y) i := by
  intro J U a b
  unfold entry
  rw [Pi.sub_apply,map_sub]
  exact sub_eq_zero.mpr ((h J U a b).trans (g J U a b).symm)

variable [TopCat.Presheaf.IsFlasque M.presheaf]

theorem extend {S : Finset ι} (n : ℕ) (i : ι) (h : ∀ j ∈ S, away p W M x j) :
    ∃ b ∈ faces p W M n, (∀ j ∈ S, away p W M b j) ∧
      ∀ J : Finset ι, J.card = n → ∀ (U : X.Opens) (a : U ≤ patch W J) (l : U ≤ W i),
        entry p W M b J a = entry p W M x (insert i J) (insert_le W a l) := by
  let V (J : Finset ι) (j : S) := patch W J ⊓ W j.val
  have e (J : Finset ι) := flasque_extend p M
    (patch_anti W (Finset.subset_insert i J)) (V J) (fun _ => inf_le_left)
    (x (insert i J)) (fun j U a l => h _ j.property _ U a (l.trans inf_le_right))
  choose b hb hz using e
  refine ⟨fun J => if J.card = n then b J else 0,fun J ne => ite_eq_right ne,?_,?_⟩
  · intro j hj J U a l
    have le : U ≤ V J ⟨j,hj⟩ := le_inf a l
    have t := congrArg (restrict p M le) (hz J ⟨j,hj⟩)
    rw [restrict_trans,map_zero] at t
    dsimp only [entry]
    split
    · exact t
    · exact map_zero _
  · intro J eq U a l
    dsimp only [entry]
    rw [ite_eq_left eq,← hb,restrict_trans]

end
end ACSP.Polarization.Finiteness.CoverComplex
