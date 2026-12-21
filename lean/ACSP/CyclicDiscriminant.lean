import ACSP.CyclicClasses

/-! # The dual lattice and the kernel for a cyclic isogeny -/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open RankOne Tate Sp
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Type} [Zero X]

def cross (v w : Fin 2 → ℚ_[p]) : ℚ_[p] := v 0 * w 1 - v 1 * w 0

theorem dual_pair_iff (v : Fin 2 → ℚ_[p]) :
    (∀ w ∈ vectors (newDiag p), cross v w ∈ PadicInt.subring p) ↔
      ∃ x : Vec Unit ℤ_[p], v = representative x := by
  constructor
  · intro h
    have l := h (pair 0 p) ((diag_vectors _ _ _).mpr ⟨0,p,dvd_refl _,rfl⟩)
    have r := (PadicInt.subring p).neg_mem
      (h (pair 1 0) ((diag_vectors _ _ _).mpr ⟨1,0,dvd_zero _,rfl⟩))
    have l' : v 0 * (p : ℚ_[p]) ∈ PadicInt.subring p := by simpa [cross,pair] using l
    have r' : v 1 ∈ PadicInt.subring p := by simpa [cross,pair] using r
    refine ⟨Sum.elim (fun _ => ⟨v 0 * p,l'⟩) (fun _ => ⟨v 1,r'⟩),?_⟩
    ext j
    fin_cases j
    · exact (mul_div_cancel_right₀ (v 0) (Picard.padic_nz p)).symm
    · rfl
  · rintro ⟨x,rfl⟩ w hw
    obtain ⟨s,t,⟨u,rfl⟩,rfl⟩ := (diag_vectors _ _ _).mp hw
    have eq : cross (representative x) (pair s ((p : ℤ_[p]) * u)) =
        ((x (.inl ()) * u - x (.inr ()) * s : ℤ_[p]) : ℚ_[p]) := by
      simp [cross,representative,pair,← mul_assoc,div_mul_cancel₀ _ (Picard.padic_nz p)]
    rw [eq]
    exact Subtype.property _

theorem dual_iff (R : Set X) (z : (0 : X) ∈ R) (ψ : X → X → ℚ_[p])
    (zero : ∀ x, ψ x 0 = 0)
    (self : ∀ x, (∀ y ∈ R, ψ x y ∈ PadicInt.subring p) ↔ x ∈ R)
    (v : Fin 2 → ℚ_[p]) (x : X) :
    (∀ w ∈ vectors (newDiag p), ∀ y ∈ R, cross v w + ψ x y ∈ PadicInt.subring p) ↔
      (∃ u : Vec Unit ℤ_[p], v = representative u) ∧ x ∈ R := by
  rw [← dual_pair_iff,← self x]
  constructor
  · intro h
    refine ⟨fun w hw => by simpa only [zero,add_zero] using h w hw 0 z,?_⟩
    intro y hy
    simpa [cross,pair] using h (pair 0 0)
      ((diag_vectors _ _ _).mpr ⟨0,0,dvd_zero _,rfl⟩) y hy
  · rintro ⟨l,r⟩ w hw y hy
    exact (PadicInt.subring p).add_mem (l w hw) (r y hy)

theorem kernel_iff (x : Vec Unit ℤ_[p]) :
    representative x ∈ vectors (stdDiag p) ↔ red x ∈ (first p).ker := by
  refine (show representative x ∈ vectors (stdDiag p) ↔ _ from
    diag_vectors (1 : ℤ_[p]) (by simp) (representative x)).trans ?_
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨s,t,_,e⟩
    have l : (s : ℚ_[p]) = (x (.inl ()) : ℚ_[p]) / p := congrFun e 0
    rw [eq_div_iff (Picard.padic_nz p)] at l
    have hx : x (.inl ()) = s * p := by
      apply PadicInt.ext
      rw [PadicInt.coe_mul,PadicInt.coe_natCast,l]
    ext (j|j) <;> cases j <;> simp [first,axes,red,hx]
  · intro e
    have h : PadicInt.toZMod (x (.inl ())) = 0 := by
      simpa [first,axes,red] using congrFun e (.inl ())
    obtain ⟨s,hs⟩ := Picard.residue_divisible _ h
    refine ⟨s,x (.inr ()),one_dvd _,?_⟩
    ext j
    fin_cases j <;> simp [pair,representative,hs,mul_div_cancel_left₀ _ (Picard.padic_nz p)]

end
end ACSP.Arithmetic.Dihedral.Cyclic
