import ACSP.HurwitzExtraGeneration

/-!
# The two known blocks of the extension

The quotient by the fixed line is the even model. On the
kernel of the top map the action is the full Weil action
modulo S, independent of the choice of lifted cocycle.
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


variable (C : CentralQuotient F G) (D : Formulas F k)
    (L : Lift D.Ω) (central : L.u negation ∈ S F k)

def lowerMap (F k : Type) [Field F] [Field k] :
    Functions F k →ₗ[k] Extra F k := (S F k).mkQ.prod 0

def extraLine (F k : Type) [Field F] [Field k] : Extra F k :=
  lowerMap F k (delta F k)

omit [Fintype F] [CharP k 2] in
theorem line_ne : extraLine F k ≠ 0 := by
  intro h
  have z : (S F k).mkQ (delta F k) = 0 :=
    congrArg (fun v : Extra F k => v.1) h
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at z
  exact one_ne_zero (delta_zero.symm.trans z.1)

omit [Fintype F] in
theorem project_lower (u : Functions F k) :
    (projectEven (lowerMap F k u)).val = symmetrize F k u := by
  change Lift.down ((S F k).mkQ u,0) = _
  rw [Lift.down_apply,zero_smul,add_zero]

omit [Fintype F] in
theorem project_line : projectEven (extraLine F k) = 0 :=
  Subtype.ext ((project_lower (delta F k)).trans delta_even)

include C D L in
theorem project_kernel :
    (projectEven (F := F) (k := k)).ker = Submodule.span k {extraLine F k} := by
  apply le_antisymm
  · intro v hv
    obtain ⟨a,e⟩ := (L.extension (D.sign C.odd) C.two).ker_span
      (y := v) (congrArg (fun u : Y F k => u.val) (LinearMap.mem_ker.mp hv))
    exact Submodule.mem_span_singleton.mpr ⟨a,e.symm⟩
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (LinearMap.mem_ker.mpr project_line))

theorem lower_action (g : J₃) (f : Functions F k) :
    extraAction C D L central (C.π g) (lowerMap F k f) =
      lowerMap F k (D.Ω g f) := by
  rw [extra_apply]
  exact ((L.extension (D.sign C.odd) C.two).incl g f).symm

theorem fixed_line (g : G) :
    extraAction C D L central g (extraLine F k) = extraLine F k := by
  obtain ⟨a,rfl⟩ := C.onto g
  rw [extraLine,lower_action,← sub_eq_zero,← map_sub]
  exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr
    (D.mass_difference C.odd C.two a)) rfl


end
end ACSP.Hurwitz.FiniteModel
