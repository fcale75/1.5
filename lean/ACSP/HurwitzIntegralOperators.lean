import ACSP.HurwitzPrincipalLimit

/-! # Compatible lifts of the shears and Fourier exchange -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

open LocalModel Hermitian.ScalarPoints
variable {K : Type} [Field K]
local notation "M" => Matrix (Fin 3) (Fin 3) ℤ_[p]

def shear (B : M) (h : B.IsSymm) : CompactSp p :=
  ⟨fromBlocks 1 B 0 1,by rw [SymplecticGroup.fromBlocks_mem_iff]; simp [h.eq]⟩

def exchange (p : ℕ) [Fact p.Prime] : CompactSp p :=
  SymplecticGroup.symJ (Fin 3) ℤ_[p]

theorem map_shear (f : ℤ_[p] →+* K) (B : M) (h : B.IsSymm) :
    mapSp f (shear B h) = Sp.upper (B.map f) (h.map _) := by
  apply Subtype.ext
  change (fromBlocks 1 B 0 1).map f = fromBlocks 1 (B.map f) 0 1
  ext (i|i) (j|j) <;> simp [Matrix.one_apply,apply_ite f]

theorem map_exchange (f : ℤ_[p] →+* K) :
    mapSp f (exchange p) = Sp.swap (Fin 3) 1 := by
  apply Subtype.ext
  rw [Sp.swap_matrix one_ne_zero]
  change (Matrix.J (Fin 3) ℤ_[p]).map f = _
  rw [Matrix.map_J]
  simp [Matrix.J]

theorem shear_compatible (B : M) (h : B.IsSymm) :
    reduce p (shear B h) = reducedShear B h ∧ embed p (shear B h) = localShear B h :=
  ⟨map_shear _ _ _,map_shear _ _ _⟩

theorem exchange_compatible :
    reduce p (exchange p) = Sp.swap (Fin 3) 1 ∧ embed p (exchange p) = Sp.swap (Fin 3) 1 :=
  ⟨map_exchange _,map_exchange _⟩

end
end ACSP.Hurwitz.Integral
