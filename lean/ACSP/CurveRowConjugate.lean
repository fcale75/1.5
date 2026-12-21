import ACSP.CurveRowDet

/-! # Integral conjugacy of quaternion actions over a local ring with two invertible -/
namespace ACSP.Arithmetic.HamiltonSplit
open Matrix SplitUnitary
noncomputable section
open scoped Matrix Classical
namespace RowPair
variable {R : Type} [CommRing R] {A B M N : Two R}


variable {S : Type} [CommRing S] (f : R →+* S)

theorem Relations.map (h : Relations A B) :
    Relations (f.mapMatrix A) (f.mapMatrix B) := by
  constructor
  · rw [← map_mul,h.first,map_neg,map_one]
  · rw [← map_mul,h.second,map_neg,map_one]
  · rw [← map_mul,h.anti,map_neg,map_mul]

theorem Relations.reflect (inj : Function.Injective f)
    (h : Relations (f.mapMatrix A) (f.mapMatrix B)) : Relations A B := by
  have i : Function.Injective (f.mapMatrix : Two R →+* Two S) := by
    intro X Y e
    exact Matrix.ext fun a b => inj (congrArg (fun Z => Z a b) e)
  constructor
  · apply i; rw [map_mul,h.first,map_neg,map_one]
  · apply i; rw [map_mul,h.second,map_neg,map_one]
  · apply i; rw [map_mul,h.anti,map_neg,map_mul]

theorem column_map (i : Fin 2) : f.mapMatrix (column i) = column i := by
  ext j k
  change f (column i j k) = _
  simp [column,Matrix.single_apply,apply_ite f]

open IsLocalRing
theorem conjugate [IsLocalRing R] (two : IsUnit (2 : R)) (h : Relations A B) (g : Relations M N) :
    ∃ C : GL (Fin 2) R, A * C.val = C.val * M ∧ B * C.val = C.val * N := by
  let π := residue R
  have : NeZero (2 : ResidueField R) := ⟨by
    simpa only [map_ofNat] using (residue_ne_zero_iff_isUnit _).mpr two⟩
  obtain ⟨i,hi⟩ := nonzero (h.map π) (π.mapMatrix M) (π.mapMatrix N)
  let X := average A B M N (column i)
  obtain ⟨e₁,e₂⟩ := intertwine h g (column i)
  have unit : IsUnit X := by
    rw [isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det]
    apply nonsingular (h.map π) (M := π.mapMatrix M) (N := π.mapMatrix N)
    · rw [← map_mul,← map_mul]; exact congrArg π.mapMatrix e₁
    · rw [← map_mul,← map_mul]; exact congrArg π.mapMatrix e₂
    · simpa only [X,average,map_sub,map_mul,column_map] using hi
  exact ⟨unit.unit,e₁,e₂⟩

end RowPair

end
end ACSP.Arithmetic.HamiltonSplit

