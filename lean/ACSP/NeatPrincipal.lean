import ACSP.NeatEigenvalues

/-! # Neatness at every level and all its conjugates -/
namespace ACSP.Picard.Sim
open Matrix Shear ClassSet LocalInertia IsUltrametricDist
open scoped Matrix
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {t : ℕ} [Fact t.Prime] {I : Type}
local notation "Ω" => AlgebraicClosure ℚ_[t]
local notation "ι" => algebraMap ℚ_[t] (AlgebraicClosure ℚ_[t])
local notation "O" => PadicInt.subring t
local notation "r" => ‖(t:ℚ_[t])‖

local notation "G" => GroupAt ℚ_[t] I

/-- The faithful representation at the split prime consists of the linear factors
and the multiplier, repeated three times to give blocks of equal size. -/
def splitBlock (j : Option I) : (G) →* Mat ℚ_[t] :=
  (blockMap j).comp (addScalar t I)

theorem conjugate_eigenvalue (j : Option I) (x g : G) {z : (AlgebraicClosure ℚ_[t])ˣ}
    (h : blockEigenvalue (splitBlock j g) z) :
    blockEigenvalue (splitBlock j (x⁻¹ * g * x)) z := by
  let f : (G) →* Mat (Ω) := (ι).mapMatrix.toMonoidHom.comp (splitBlock j)
  obtain ⟨v,hv,e⟩ := h
  change (f g) *ᵥ v = z.val • v at e
  refine ⟨(f x⁻¹) *ᵥ v,?_,?_⟩
  · intro eq
    have a := congrArg (fun w => f x *ᵥ w) eq
    change f x *ᵥ (f x⁻¹ *ᵥ v) = f x *ᵥ 0 at a
    rw [mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,one_mulVec,mulVec_zero] at a
    exact hv a
  change f (x⁻¹*g*x) *ᵥ (f x⁻¹ *ᵥ v) = _
  rw [mulVec_mulVec,← map_mul,mul_inv_cancel_right,map_mul,← mulVec_mulVec,e,mulVec_smul]

def levelEigenvalues (K : Subgroup (G)) : Set (Ω)ˣ :=
  {z | ∃ (g x : G) (j : Option I), x⁻¹*g*x ∈ K ∧ blockEigenvalue (splitBlock j g) z}

def NeatLevel (K : Subgroup (G)) : Prop :=
  ∀ z ∈ Subgroup.closure (levelEigenvalues K), IsOfFinOrder z → z = 1

theorem full_neat (q : ℕ) : NeatLevel (fullLevel t I q) := by
  have le : Subgroup.closure (levelEigenvalues (fullLevel t I q)) ≤
      (neatUnits t).toSubgroup := by
    apply (Subgroup.closure_le _).mpr
    rintro z ⟨g,x,j,hx,hz⟩
    have deep := full_anti (Nat.zero_le q) hx
    exact principal_eigenvalue (deep.2 j) (conjugate_eigenvalue j x g hz)
  intro z hz tors
  obtain ⟨n,pos,e⟩ := isOfFinOrder_iff_pow_eq_one.mp tors
  exact neat_units_torsion (le hz) pos e

end
end ACSP.Picard.Sim

