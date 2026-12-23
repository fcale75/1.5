import ACSP.HurwitzExtraAction

/-!
# Generation by any vector with nonzero image in the top quotient

First its orbit projects onto all even functions. The lower
extension then contains the missing line by the shear and
one-coordinate Fourier argument of HurwitzLevels.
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
    (L : Lift D.Ω) (central : L.u negation ∈ S F k)

theorem extra_full [DecidableEq F] (U : Submodule k (Extra F k))
    (st : Stable (extraAction C D L central) U)
    (hits : ∃ u ∈ U, topMap F k u ≠ 0) : U = ⊤ := by
  have stable : Stable (evenAction C D) (U.map projectEven) := by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,st g v hv,project_equivariant C D L central g v⟩
  have all : U.map projectEven = ⊤ := by
    apply full C D _ stable
    obtain ⟨v,hv,n⟩ := hits
    refine ⟨_,⟨v,hv,rfl⟩,?_⟩
    rw [in_simple,at_zero]
    exact n
  let W := L.extension (D.sign C.odd) C.two
  apply W.full_of_formulas U _ _ D.add D.nt _ (D.fourier 0)
  · intro g v hv
    have e := st (C.π g) v hv
    rwa [extra_apply] at e
  · intro y
    have h : projectEven y ∈ U.map projectEven := by rw [all]; exact Submodule.mem_top
    obtain ⟨z,hz,eq⟩ := h
    exact ⟨z,hz,congrArg (fun u : Y F k => u.val) eq⟩
  intro i t
  obtain ⟨B,h,e⟩ := diagonal C D i t
  exact ⟨upper B h,e⟩

local notation "K" => ZMod 5

theorem extra_size : finrank k (Extra K k) = 64 := by
  obtain ⟨e,h⟩ := dimensions K k (by decide)
  rw [ZMod.card] at e
  omega

theorem lifts_five (C : CentralQuotient K G) (D : Formulas K k)
    (h : VanishingTwo (GroupSp (Fin 3) K) k) : ∃ L : Lift D.Ω, L.u negation ∈ S K k := by
  obtain ⟨L⟩ := lift_exists (D.sign C.odd) C.two D.fixes_mass h
  exact ⟨L,lifted_sign C D twoUnit (by decide) L⟩


end
end ACSP.Hurwitz.FiniteModel
