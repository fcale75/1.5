import ACSP.RankOneWeyl
import ACSP.RelationSplitting

/-! # The torus relation for one symplectic plane -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

/-- First express each root element by commutators. This makes the
value of the final relation independent of the lifts of the letters. -/
def upperWord (t : K) : derived (H) :=
  ⟨⁅FreeGroup.of (levi (twiceMatrix I K)),FreeGroup.of
    (upperShear ((3:K)⁻¹ • param i t))⁆,
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

def lowerWord (t : K) : derived (H) :=
  let g := FreeGroup.of (swap I (1:K))
  ⟨g * (upperWord i (-t)).val * g⁻¹,
    Subgroup.Normal.conj_mem inferInstance _ (upperWord i (-t)).property g⟩

def weylWord (t : Kˣ) : derived (H) :=
  upperWord i t.val * lowerWord i (-t.inv) * upperWord i t.val

def torusWord (t : Kˣ) : derived (H) := weylWord i t * weylWord i (-1)

theorem upper_value (t : K) : projection (H) (upperWord i t) = x i t :=
  upperShear_dilation.projects K (value_on (G := H)) (param i t)

theorem lower_value (t : K) : projection (H) (lowerWord i t) = y i t := by
  let g := FreeGroup.of (swap I (1:K))
  change Relations.value (H) (g * (upperWord i (-t)).val * g⁻¹) = _
  have e : Relations.value (H) (upperWord i (-t)).val = x i (-t) := upper_value i (-t)
  rw [map_mul,map_mul,map_inv,e]
  unfold g
  rw [value_on,conjugate_x]

theorem weyl_value (t : Kˣ) : projection (H) (weylWord i t) = w i t := by
  rw [weylWord,map_mul,map_mul,upper_value,lower_value]
  rfl

theorem torus_value (t : Kˣ) : projection (H) (torusWord i t) = h i t := by
  rw [torusWord,map_mul,weyl_value,weyl_value]
  rfl

def relation (a b : Kˣ) : relations (H) :=
  ⟨torusWord i a * torusWord i b * (torusWord i (a*b))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,torus_value,torus_value,torus_value,
      h_mul,mul_inv_cancel]⟩

variable [MeasurableSpace (GroupSp I K)]

def symbol : BorelKernel (1 : Unit →* H) →+ (Kˣ → Kˣ → Kernel.Circle) where
  toFun c a b := test (H) c (relation i a b)
  map_zero' := by ext a b; rw [map_zero]; rfl
  map_add' x y := by ext a b; rw [map_add]; rfl

theorem symbol_value (c : localCocycles (H)) (a b : Kˣ) :
    symbol i (QuotientAddGroup.mk' (borelBoundaries (1 : Unit →* H)) c) a b =
      (evaluate c (relation i a b).val.val).coord := rfl

end RankOne

end
end ACSP.Sp

