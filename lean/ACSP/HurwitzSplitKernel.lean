import ACSP.HurwitzSplitInjectivity

/-! # Reduction modulo p on the order and on integral matrices -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace Splitting
variable (S : Splitting (ZMod p))

theorem reduce_zero (x : order) :
    S.reduce x = 0 ↔ (p : order) ∣ x := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,e⟩ : ∃ a b c d : ℤ, Tuple.val (a,b,c,d) = x.val := by
      obtain ⟨⟨a,b,c,d⟩,e⟩ := Tuple.of_order x.property
      exact ⟨a,b,c,d,e⟩
    change S.image (digits x.val) = 0 at h
    rw [← e,digits_val,image_kernel] at h
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,⟨t,rfl⟩⟩ := h
    let y : Tuple := (u,v,w,t)
    refine ⟨⟨y.val,y.integral⟩,Subtype.ext ?_⟩
    rw [Subring.coe_mul,Subring.coe_natCast,← e]
    change (y.scale p).val = (p:Q) * y.val
    rw [Tuple.value_scale,Int.cast_natCast]
    exact congrArg (fun q : Q => q * y.val) (Quaternion.coe_natCast (R := ℚ) p)
  rintro ⟨y,rfl⟩
  rw [map_mul,map_natCast]
  have h : (p : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
    rw [← map_natCast (Matrix.scalar (Fin 2) (α := ZMod p)), ZMod.natCast_self, map_zero]
  rw [h,zero_mul]

theorem matrix_zero (x : Matrix (Fin 3) (Fin 3) order) :
    S.matrixMap x = 0 ↔ ∀ i j, (p:order) ∣ x i j := by
  let e := (Matrix.compRingEquiv (Fin 3) (Fin 2) (ZMod p)).trans
    (Matrix.reindexRingEquiv (ZMod p) pairedIndex.symm)
  change e (S.reduce.mapMatrix x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective]
  constructor
  · intro h i j
    exact (S.reduce_zero _).mp (congrArg (fun m => m i j) h)
  intro h
  exact Matrix.ext fun i j => (S.reduce_zero _).mpr (h i j)

end Splitting

end
end ACSP.Hurwitz.Arithmetic
