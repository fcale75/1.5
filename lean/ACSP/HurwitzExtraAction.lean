import ACSP.HurwitzLeviMass

/-!
# The extension on the projective group

The underlying space is the quotient of all functions by S,
together with one more copy of the scalars. Its map to even
functions is symmetrization plus a multiple of the point mass.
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

def extraAction : G →* Extra F k ≃ₗ[k] Extra F k :=
  C.π.liftOfSurjective C.onto ⟨L.moduleAction (D.sign C.odd) C.two,by
    intro g h
    apply MonoidHom.mem_ker.mpr
    rcases (C.ker g).mp h with rfl|rfl
    · exact map_one _
    exact L.action_center (D.sign C.odd) C.two central⟩

theorem extra_apply (g : J₃) :
    extraAction C D L central (C.π g) = L.moduleAction (D.sign C.odd) C.two g := by
  unfold extraAction MonoidHom.liftOfSurjective
  rw [MonoidHom.liftOfRightInverse_comp_apply]

def topMap (F k : Type) [Field F] [Field k] : Extra F k →ₗ[k] k :=
  LinearMap.snd k _ _

def projectEven : Extra F k →ₗ[k] Y F k :=
  Lift.down.codRestrict _ (by
    rintro ⟨v,a⟩
    obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective v
    rw [Lift.down_apply]
    refine (Y F k).add_mem ((even_iff _).mpr ?_) ((Y F k).smul_mem _ delta_even)
    intro x
    simp [symmetrize,add_comm])

omit [Fintype F] in
theorem at_zero (v : Extra F k) : (projectEven v).val 0 = topMap F k v := by
  obtain ⟨v,a⟩ := v
  obtain ⟨f,rfl⟩ := (S F k).mkQ_surjective v
  change Lift.down ((S F k).mkQ f,a) 0 = a
  rw [Lift.down_apply,Pi.add_apply,Pi.smul_apply,delta_zero,smul_eq_mul,mul_one]
  change f 0 + f (-0) + a = a
  rw [neg_zero,CharTwo.add_self_eq_zero,zero_add]

theorem project_equivariant (g : G) (v : Extra F k) :
    projectEven (extraAction C D L central g v) = evenAction C D g (projectEven v) := by
  obtain ⟨a,rfl⟩ := C.onto g
  apply Subtype.ext
  rw [extra_apply,even_apply]
  exact (L.extension (D.sign C.odd) C.two).proj a v

theorem top_fixed (g : G) (v : Extra F k) :
    topMap F k (extraAction C D L central g v) = topMap F k v := by
  obtain ⟨a,rfl⟩ := C.onto g
  rw [extra_apply]
  rfl


end
end ACSP.Hurwitz.FiniteModel
