import Mathlib.Topology.Algebra.Group.Matrix
import ACSP.ResidueDual
import ACSP.CompletedResidue

/-!
# Lifting SL₂ over the residue field

Lift all four entries and correct the first row by the inverse
determinant. The correcting factor reduces to one.
-/
namespace ACSP.Arithmetic.SLReduction
open Filter Topology Matrix IsLocalRing
noncomputable section
variable {R : Type} [CommRing R] [IsLocalRing R]
local notation "G" => SpecialLinearGroup (Fin 2) R
local notation "k" => ResidueField R
local notation "π" => residue R
local notation "m" => maximalIdeal R

theorem lift (g : SpecialLinearGroup (Fin 2) k) :
    ∃ x : G, SpecialLinearGroup.map π x = g := by
  choose f hf using (residue_surjective (R := R))
  let y : Matrix (Fin 2) (Fin 2) R := Matrix.of (fun i j => f (g.val i j))
  have red : (π).mapMatrix y = g.val := Matrix.ext fun i j => hf _
  have one : π y.det = 1 := by rw [RingHom.map_det,red,g.property]
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit y.det).mp (by rw [one]; exact one_ne_zero)
  let a : Matrix (Fin 2) (Fin 2) R := !![u.inv,0;0,1]
  have det : (a * y).det = 1 := by
    rw [det_mul,← hu]
    simp [a,det_fin_two]
  have eq : (π).mapMatrix a = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,one_apply,hu,one]
  refine ⟨⟨_,det⟩,Subtype.ext ?_⟩
  change (π).mapMatrix (a * y) = g.val
  rw [map_mul,eq,one_mul,red]

omit [IsLocalRing R] in
theorem compact [TopologicalSpace R] [IsTopologicalRing R] [T1Space R] [CompactSpace R] :
    CompactSpace G := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) R) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → R))
  exact SpecialLinearGroup.isClosedEmbedding_val.compactSpace

end
end ACSP.Arithmetic.SLReduction

