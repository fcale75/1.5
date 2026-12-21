import ACSP.CommonTorus
import ACSP.DiagonalForm
import ACSP.ReductionChange

/-! # Two lattices on one symplectic pair

If both levels contain the stabilizers of their lattices on this pair,
simultaneous diagonal coordinates give the same diagonal torus in both.
Neither lattice has to be normalized by the full stabilizer of the other.
-/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def vectors (d : Fin 2 → ℚ_[p]ˣ) : Set (Fin 2 → ℚ_[p]) :=
  Set.range fun x : Fin 2 → ℤ_[p] => (gramMatrix d).val *ᵥ (fun i => (x i : ℚ_[p]))

def integralCopy (d : Fin 2 → ℚ_[p]ˣ) : Group₂ ℤ_[p] →* Group₂ ℚ_[p] :=
  (SLReduction.action (gramMatrix d)).toMonoidHom.comp
    (SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]))

theorem maps_vectors (d : Fin 2 → ℚ_[p]ˣ) (g : Group₂ ℤ_[p]) {v}
    (hv : v ∈ vectors d) : (integralCopy d g).val *ᵥ v ∈ vectors d := by
  obtain ⟨x,rfl⟩ := hv
  let f := algebraMap ℤ_[p] ℚ_[p]
  let h := SpecialLinearGroup.map f g
  let b := gramMatrix d
  refine ⟨g.val *ᵥ x,?_⟩
  change b.val *ᵥ (fun i => f ((g.val *ᵥ x) i)) =
    (b.val * h.val * b.inv) *ᵥ (b.val *ᵥ (fun i => f (x i)))
  rw [mulVec_mulVec,Matrix.mul_assoc _ b.inv,b.inv_val,Matrix.mul_one,← mulVec_mulVec]
  congr 1


theorem stabilizes (d : Fin 2 → ℚ_[p]ˣ) (g : Group₂ ℤ_[p]) (v : Fin 2 → ℚ_[p]) :
    (integralCopy d g).val *ᵥ v ∈ vectors d ↔ v ∈ vectors d := by
  refine ⟨fun h => ?_,maps_vectors d g⟩
  have t := maps_vectors d g⁻¹ h
  rw [mulVec_mulVec,← SpecialLinearGroup.coe_mul,← map_mul,inv_mul_cancel,map_one,
    SpecialLinearGroup.coe_one,one_mulVec] at t
  exact t

theorem torus_copy (d : Fin 2 → ℚ_[p]ˣ) (a : ℤ_[p]ˣ) :
    integralCopy d (torus a) = SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (torus a) := by
  let h := SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (torus a)
  let b := gramMatrix d
  have e : b.val * h.val = h.val * b.val := by
    ext i j
    rw [show b.val = Matrix.diagonal (fun i => (d i).val) from rfl,
      diagonal_mul,mul_diagonal]
    by_cases eq : i = j
    · subst j
      exact mul_comm _ _
    have z : (torus a).val i j = 0 := by
      fin_cases i <;> fin_cases j <;> first | exact (eq rfl).elim | rfl
    have t : h.val i j = 0 :=
      (congrArg (algebraMap ℤ_[p] ℚ_[p]) z).trans (map_zero _)
    rw [t,mul_zero,zero_mul]
  apply Subtype.ext
  change b.val * h.val * b.inv = h.val
  rw [e,Matrix.mul_assoc,b.val_inv,Matrix.mul_one]

variable {A : Type} [Group A] [TopologicalSpace A]
    {P Q : OpenSubgroup A} (i : Group₂ ℚ_[p] →* A)
    (d e : Fin 2 → ℚ_[p]ˣ)

def Admits (P : OpenSubgroup A) : Prop :=
  ∀ g : Group₂ ℚ_[p], (∀ v, g.val *ᵥ v ∈ vectors d ↔ v ∈ vectors d) → i g ∈ P

def common (left : Admits i d P) (right : Admits i e Q) : CommonTorus p P Q where
  first := (i.comp (integralCopy d)).codRestrict _ fun g => left _ (stabilizes d g)
  second := (i.comp (integralCopy e)).codRestrict _ fun g => right _ (stabilizes e g)
  agree := fun a => by
    change i (integralCopy d (torus a)) = i (integralCopy e (torus a))
    rw [torus_copy,torus_copy]

end
end ACSP.Arithmetic.Dihedral.RankOne
