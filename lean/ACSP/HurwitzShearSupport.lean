import ACSP.HurwitzProjectiveAxes
import ACSP.Generation

/-!
# A stable subspace of even functions is determined by its support

The multipliers for a single symmetric pair of matrix entries
separate distinct orbits of the sign involution.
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


omit [Fintype F] in
theorem orbit_entry (two : (2 : F) ≠ 0) (a : F) (i j : Fin 3) (x : Space F) :
    quadratic (single i j a + single j i a) x = a * (x i * x j) := by
  rw [quadratic,add_mulVec,single_mulVec,single_mulVec,dotProduct_add]
  change (x ⬝ᵥ Pi.single i (a * x j) + x ⬝ᵥ Pi.single j (a * x i)) / 2 = _
  rw [dotProduct_single,dotProduct_single,div_eq_iff two]
  ring

open Weil
variable (C : CentralQuotient F G) (D : Formulas F k)
    (U : Submodule k (Y F k)) (st : Stable (evenAction C D) U)

include st in
theorem separates [TopologicalSpace F] [DiscreteTopology F] :
    Generation.Separates (U.map (Y F k).subtype) := by
  let ψ : Multiplicative F →* kˣ :=
    { toFun := fun a => D.ψ a.toAdd
      map_one' := D.at_zero
      map_mul' := fun a b => D.add a.toAdd b.toAdd }
  refine Projection.shear_separates ψ D.nt ?_
  intro a i j
  have symm : (single i j a + single j i a).IsSymm := by
    rw [IsSymm,transpose_add,transpose_single,transpose_single,add_comm]
  refine ⟨IsLocallyConstant.of_discrete _,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  let g := upper _ symm
  refine ⟨_,st (C.π g) v hv,?_⟩
  change (evenAction C D (C.π g) v).val = _
  rw [even_apply]
  funext x
  rw [D.shear _ symm,orbit_entry C.two]
  rfl

def Hits (x : Space F) : Prop := ∃ f ∈ U, f.val x ≠ 0

include st in
theorem patch (f : Y F k) (touch : ∀ x, f.val x ≠ 0 → Hits U x) : f ∈ U := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  have h : f.val ∈ U.map (Y F k).subtype := by
    refine Generation.patch (separates C D U st) (IsLocallyConstant.of_discrete _)
      (Set.toFinite _).isCompact (fun x => ((even_iff _).mp f.property x).symm) ?_
    intro x hx
    obtain ⟨g,u,nz⟩ := touch x hx
    exact ⟨g.val,⟨g,u,rfl⟩,IsLocallyConstant.of_discrete _,(Set.toFinite _).isCompact,
      fun t => ((even_iff _).mp g.property t).symm,nz⟩
  obtain ⟨g,hg,e⟩ := h
  exact (show g = f from Subtype.ext e) ▸ hg


end
end ACSP.Hurwitz.FiniteModel
