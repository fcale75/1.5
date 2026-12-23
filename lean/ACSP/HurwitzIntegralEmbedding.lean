import ACSP.HurwitzCompactSymplectic

/-! # The image of the integral symplectic group in the rational points -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter Hermitian.ScalarPoints
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "J₆" => Fin 3 ⊕ Fin 3

theorem continuous_embed (p : ℕ) [Fact p.Prime] : Continuous (embed p) :=
  (continuous_subtype_val.matrix_map
    (show Continuous (PadicInt.Coe.ringHom : ℤ_[p] → ℚ_[p]) from continuous_subtype_val)).subtype_mk _

theorem injective_embed (p : ℕ) [Fact p.Prime] : Function.Injective (embed p) := by
  intro x y h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun g : Sp.GroupSp (Fin 3) ℚ_[p] => g.val i j) h)

theorem range_embed (x : Sp.GroupSp (Fin 3) ℚ_[p]) :
    x ∈ (embed p).range ↔ ∀ i j, ‖x.val i j‖ ≤ 1 := by
  constructor
  · rintro ⟨y,rfl⟩ i j
    exact (y.val i j).property
  intro h
  let A : Matrix J₆ J₆ ℤ_[p] := Matrix.of (fun i j => ⟨x.val i j,h i j⟩)
  let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have e : A.map f = x.val := rfl
  have mem : A ∈ symplecticGroup (Fin 3) ℤ_[p] := by
    rw [SymplecticGroup.mem_iff]
    have eq := SymplecticGroup.mem_iff.mp x.property
    rw [← e,← Matrix.transpose_map,← Matrix.map_J (Fin 3) f,← Matrix.map_mul,
      ← Matrix.map_mul] at eq
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun M => M i j) eq)
  exact ⟨⟨A,mem⟩,Subtype.ext e⟩

end
end ACSP.Hurwitz.Integral
