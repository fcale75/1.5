import ACSP.CurvePlaneScalar

/-! # A sum of local maps to one curve determines the global Tate map -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]

variable [DecidableEq J] (b : Basis J ℚ F)
    (e : ∀ v : OddPlace F, (Fin 2 → FieldAt v) →+ Points k)
    (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
namespace CurvePlane


def entries (i : I) : Vec I Kᵥ →+ (Fin 2 → Kᵥ) where
  toFun y := ![y (.inl i),y (.inr i)]
  map_zero' := by ext j; fin_cases j <;> rfl
  map_add' := by intros; ext j; fin_cases j <;> rfl

def evaluate : Vec I Kᵥ →+ (I × J → Points k) where
  toFun y p := values b e v (entries v p.1 y) p.2
  map_zero' := by funext p; simp
  map_add' := by intros; funext p; simp

def IntegralKernel : Prop :=
  ∀ (t : OddPlace F) (y : Fin 2 → FieldAt t), values b e t y = 0 ↔ ∀ i, y i ∈ ringAt t

def matrixOnPoints (I : Type) (k : Type) [Field k] (z : J → J → ℤ) :
    (I × J → Points k) →+ (I × J → Points k) where
  toFun x p := ∑ j, z p.2 j • x (p.1,j)
  map_zero' := by funext p; simp
  map_add' := by intros; funext p; simp [smul_add,Finset.sum_add_distrib]

variable {b e}
def family (I : Type) (st : StableBasis b) (ker : IntegralKernel b e) :
    OddFamily F I (I × J → Points k) where
  localPoint := evaluate b e
  integral t y := by
    constructor
    · intro h
      have hi (i : I) := (ker t (entries t i y)).mp (funext fun j => congrFun h (i,j))
      rintro (i|i)
      · exact hi i 0
      · exact hi i 1
    intro h
    funext p
    apply congrFun ((ker t (entries t p.1 y)).mpr ?_) p.2
    intro j
    fin_cases j
    · exact h (.inl p.1)
    · exact h (.inr p.1)
  respects a := by
    obtain ⟨z,hz⟩ := st a
    refine ⟨matrixOnPoints I k z,fun t y => ?_⟩
    funext p
    have eq : entries t p.1 (Residues.embed t a • y) = Residues.embed t a • entries t p.1 y := by
      funext i; fin_cases i <;> rfl
    change ∑ j, z p.2 j • values b e t (entries t p.1 y) j =
      values b e t (entries t p.1 (Residues.embed t a • y)) p.2
    rw [eq,values_scalar b e t a p.2 _ (hz p.2)]

end CurvePlane

end
end ACSP.Arithmetic.HamiltonSplit

