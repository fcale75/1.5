import ACSP.QuaternionLatticeAction

/-! # The actual congruence kernel at every full lattice -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Principal Kernel
noncomputable section
variable {D W T : Type} [DivisionRing D] [StarRing D] [AddCommGroup W] [Module D W]
    (H : Form D W) [Fintype T] [DecidableEq T] (b : W ≃+ (T → ℚ))

theorem integral_columns (g : H.group)
    (h : ∀ i j : T, ∃ z : ℤ, inBasis H b g (Pi.single j 1) i = z) :
    preservesBasisLattice H b g := by
  choose z hz using h
  intro x
  refine ⟨fun i => ∑ j, x j * z i j,?_⟩
  funext i
  rw [rational_expansion]
  simp only [rationalValues,hz,Int.cast_sum,Int.cast_mul]

local notation "Γ" => latticeStabilizer H b
local notation "A" => latticeRepresentation H b

def basisModel : IntegralModel (Γ).subtype A where
  injective := (Γ).subtype_injective
  coords := actionEntries (definingAction H) b
  agree := by
    intro g
    funext ⟨u,i,j⟩
    have eq (a : Γ) : inBasis H b a.val (Pi.single j 1) i =
        (((A) a (Pi.single j 1) i : ℤ) : ℚ) := by
      have h := integerMap_apply H b a (Pi.single j 1)
      rw [show rationalValues (Pi.single j 1) = Pi.single j 1 by
        funext t; simp [rationalValues,Pi.single_apply,apply_ite]] at h
      exact congrFun h.symm i
    cases u
    · exact eq g
    exact eq g⁻¹
  integral := by
    intro g h
    exact ⟨⟨g,integral_columns H b g (fun i j => h (false,i,j)),
      integral_columns H b g⁻¹ (fun i j => h (true,i,j))⟩,rfl⟩

theorem basisModel_defining : modelsAction (definingAction H) (basisModel H b) :=
  modelsAction.of_entries b rfl

theorem lattice_order_two (h : ActionOrderTwo (definingAction H)) :
    Nonempty (Kernel.Ab (Principal.projection A).ker ≃ₜ+ ZMod 2) ∧ Finite (Kernel.Ab (Principal.projection A).ker) :=
  h (basisModel H b) (basisModel_defining H b)

theorem lattice_infinite (h : ActionInfinite (definingAction H)) :
    Infinite (Kernel.Ab (Principal.projection A).ker) ∧ Infinite (Principal.projection A).ker :=
  h (basisModel H b) (basisModel_defining H b)

end
end ACSP.Arithmetic.IntegralRows
