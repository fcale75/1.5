import ACSP.HurwitzConnectedSupport

/-!
# Submodules of the projective even Weil representation

Every nonzero submodule contains the functions vanishing at zero.
A vector nonzero at zero generates all even functions. A fixed
vector would give a fixed line meeting the all-ones point, where
the diagonal shears act through a nontrivial character.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


open Weil
variable (C : CentralQuotient F G) (D : Formulas F k)
    (U : Submodule k (Y F k)) (st : Stable (evenAction C D) U)

include st in
theorem contains_simple (ne : U ≠ ⊥) : (includeS F k).range ≤ U := by
  intro f h
  apply patch C D U st
  intro x hx
  exact everywhere C D U st ne x (fun e => hx (e.symm ▸ (in_simple f).mp h))

include st in
theorem full (h : ∃ u ∈ U, u ∉ (includeS F k).range) : U = ⊤ := by
  obtain ⟨u,hu,off⟩ := h
  rw [in_simple] at off
  have ne : U ≠ ⊥ := by
    intro e
    rw [e,Submodule.mem_bot] at hu
    exact off (by rw [hu]; rfl)
  apply top_unique
  intro f _
  apply patch C D U st
  intro x _
  by_cases e : x = 0
  · exact e.symm ▸ (show Hits U 0 from ⟨u,hu,off⟩)
  exact everywhere C D U st ne x e

theorem no_fixed (y : Y F k) (fixed : ∀ g, evenAction C D g y = y) : y = 0 := by
  by_contra nz
  let T := Submodule.span k ({y} : Set (Y F k))
  have all (v : Y F k) (hv : v ∈ T) (g : G) : evenAction C D g v = v := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,fixed]
  have stable : Stable (evenAction C D) T := fun g v hv => by rw [all v hv]; exact hv
  have ne : T ≠ ⊥ :=
    (Submodule.ne_bot_iff T).mpr ⟨y,Submodule.subset_span rfl,nz⟩
  obtain ⟨v,hv,h⟩ := everywhere C D T stable ne 1 one_ne_zero
  obtain ⟨a,ha⟩ := D.nt
  have symm : (single (0 : Fin 3) (0 : Fin 3) a + single 0 0 a).IsSymm := by
    rw [IsSymm,transpose_add,transpose_single]
  have e := even_apply C D (upper _ symm) v
  rw [all v hv] at e
  have atOne := congrFun e (1 : Space F)
  rw [D.shear,orbit_entry C.two,Pi.one_apply,mul_one,mul_one] at atOne
  apply ha
  apply Units.ext
  exact mul_right_cancel₀ h (atOne.symm.trans (one_mul _).symm)

theorem essential [DecidableEq F] (E : Formulas F k) (c : F) (nc : c ≠ 0)
    (opp : ∀ a, D.ψ (c^2*a) = E.ψ (-a)) :
    LevelSpace.Essential (simpleAction C E) (evenAction C D) := by
  refine ⟨no_fixed C D,?_⟩
  intro T ht ne
  refine ⟨embedding C c,embedding_equivariant C D E c nc opp,embedding_ne C c nc,?_⟩
  rw [embedding_range C c nc]
  exact contains_simple C D T ht ne


end
end ACSP.Hurwitz.FiniteModel
