import ACSP.TameCommutator
import ACSP.AdjointPower

/-! # Adjoint Euler polynomial for scalar wild inertia of odd order -/
namespace ACSP.LocalInertia
open OddDivision IsUltrametricDist
open scoped commutatorElement
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(AlgebraicClosure K/K)
open Matrix
variable {k : Type} [Field k] [CharZero k]
local notation "M" => Matrix (Fin 2) (Fin 2) k

theorem inertia_normal (K : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [IsUltrametricDist K] : (inertia K).Normal := by
  constructor
  intro g hg h x hx
  change ‖h (g (h.symm x)) - x‖ < 1
  have e := norm_act h (g (h.symm x) - h.symm x)
  rw [map_sub,AlgEquiv.apply_symm_apply] at e
  exact e.trans_lt (hg _ ((norm_act h.symm x).trans_le hx))

attribute [local instance] inertia_normal

def OddScalars (τ : G →* GL (Fin 2) k) : Prop := ∀ g ∈ wild K, ∃ c : k,
  (τ g).val = c • (1:M) ∧ ∃ n : ℕ, Odd n ∧ c^n = 1

omit [CharZero k] in
theorem OddScalars.abelian (τ : G →* GL (Fin 2) k) (sc : OddScalars τ) (g : G) (hg : g ∈ inertia K)
    (h : G) (hh : h ∈ inertia K) : Commute (τ g) (τ h) := by
  obtain ⟨c,eq,n,odd,pow⟩ := sc _ (inertia_commutator hg hh)
  have det : (τ ⁅g,h⁆).val.det = 1 := by
    change (GeneralLinearGroup.det (τ ⁅g,h⁆)).val = 1
    rw [map_commutatorElement,map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    rfl
  rw [eq,det_smul,Fintype.card_fin,det_one,mul_one] at det
  obtain ⟨m,rfl⟩ := odd
  rw [pow_succ,pow_mul,det,one_pow,one_mul] at pow
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
  exact Units.ext (by rw [eq,pow,one_smul,Units.val_one])

theorem tame_euler (τ : G →* GL (Fin 2) k) (sc : OddScalars τ) (f : G) {q : ℕ}
    (frob : ∀ x : Ω, ‖x‖ ≤ 1 → ‖f x - x ^ q‖ < 1)
    (nonzero : ACSP.Adjoint.euler (inertia K) τ f 1 ≠ 0) :
    Module.finrank k (ACSP.Adjoint.fixed (inertia K) τ) = 1 ∧
    ∃ a : k, (a = -1 ∨ a = (q:k)⁻¹) ∧
      ∀ z : k, ACSP.Adjoint.euler (inertia K) τ f z = 1 - z*a := by
  obtain ⟨g,hg,nz⟩ := ACSP.Adjoint.nonscalar _ τ f nonzero
  obtain ⟨dim,a,ne,eig,eu⟩ := ACSP.Adjoint.euler_line _ τ f nonzero
    (OddScalars.abelian τ sc) hg nz
  obtain ⟨c,eq,-⟩ := sc _ (tame_power hg f frob)
  refine ⟨dim,a,ACSP.Adjoint.frob_value (q := q) (c := c) nz ne eig ?_,eu⟩
  have h := congrArg (fun X : M => X * (τ (g^q)).val) eq
  simp only [map_mul,map_inv,Units.val_mul,mul_assoc,Units.inv_mul,mul_one,Matrix.smul_mul,one_mul] at h
  rw [mul_assoc]
  simpa only [_root_.map_pow,Units.val_pow_eq_pow_val] using h

end
end ACSP.LocalInertia
