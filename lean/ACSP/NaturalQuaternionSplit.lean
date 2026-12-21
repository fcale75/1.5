import ACSP.DiagonalRowsRing

/-! # The row equivalence commutes with arbitrary changes of scalars -/
namespace ACSP.Hermitian.ScalarPoints
open Matrix
open scoped Matrix Quaternion
noncomputable section
variable {F K R S I : Type} [Field F] [Field K] [CommRing R] [CommRing S]
    {a b : F} {ι : F →+* K}

structure Root (a b : F) (ι : F →+* K) where
  r : K
  square : r ^ 2 = ι a
  nz : r ≠ 0
  other : ι b ≠ 0
  two : (2 : K) ≠ 0

namespace Root
variable (p : Root a b ι) (s : K →+* R) (t : K →+* S) (d : I → Fˣ)

def chart : Coeff a b (s.comp ι) ≃ₐ[R] Two R :=
  matrixEquiv (s p.r) (s (2:K)⁻¹) (s p.r⁻¹) (s (ι b)⁻¹)
    (by rw [← map_pow,p.square]; rfl)
    (by rw [← map_ofNat s 2,← map_mul,mul_inv_cancel₀ p.two,map_one])
    (by rw [← map_mul,mul_inv_cancel₀ p.nz,map_one])
    (by change s (ι b) * _ = _; rw [← map_mul,mul_inv_cancel₀ p.other,map_one])

theorem chart_star (x : Coeff a b (s.comp ι)) :
    p.chart s (star x) = adjugate (p.chart s x) := realization_star (s p.r) x

theorem chart_change (f : R →+* S) (hf : f.comp s = t)
    (x : Coeff a b (s.comp ι)) :
    p.chart t (change a b (s.comp ι) (t.comp ι) f (by rw [← RingHom.comp_assoc,hf]) x) =
      (p.chart s x).map f := by
  subst t
  change realization (f (s p.r)) (change _ _ _ _ _ _ x) = (realization (s p.r) x).map f
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realization,change]

variable [Fintype I] [DecidableEq I]

def model : RowModel (diagonal a b (s.comp ι) d) R I :=
  rowModel d (p.chart s) (p.chart_star s)

theorem rows_change (f : R →+* S) (hf : f.comp s = t) (x : I → Coeff a b (s.comp ι)) (i : Fin 2) :
    (p.model t d).rows (change a b (s.comp ι) (t.comp ι) f
      (by rw [← RingHom.comp_assoc,hf]) ∘ x) i = f ∘ (p.model s d).rows x i := by
  subst t
  change row d (p.chart _) _ i = f ∘ row d (p.chart s) x i
  funext j
  rcases j with j|j <;>
    simp only [row,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,chart_change p s _ f rfl,
      Matrix.map_apply,RingHom.comp_apply,map_mul]

theorem natural (f : R →+* S) (hf : f.comp s = t) (g : GroupSp I R)
    (x : I → Coeff a b (s.comp ι)) :
    let z := change a b (s.comp ι) (t.comp ι) f (by rw [← RingHom.comp_assoc,hf])
    z ∘ ((p.model s d).equiv g).val x =
      ((p.model t d).equiv ⟨g.val.map f,SymplecticGroup.map_mem g.property f⟩).val (z ∘ x) := by
  intro z
  apply (p.model t d).rows.injective
  funext i
  change (p.model t d).rows (z ∘ ((p.model s d).action g).val x) i =
    (p.model t d).rows (((p.model t d).action
      ⟨g.val.map f,SymplecticGroup.map_mem g.property f⟩).val (z ∘ x)) i
  unfold z
  rw [p.rows_change s t d f hf,RowModel.action_rows,RowModel.action_rows,p.rows_change s t d f hf]
  exact funext (f.map_mulVec g.val _)

end Root
end
end ACSP.Hermitian.ScalarPoints
