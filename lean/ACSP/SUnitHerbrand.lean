import ACSP.AugmentedNorm

/-! # The Herbrand quotient of S-units for odd cyclic extensions

The extra trivial summand contributes [L:F]. The infinite places
have trivial stabilizers. Each finite orbit contributes its local
degree. No reciprocity theorem is used.
-/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Herbrand
open scoped Classical
attribute [local instance] primeAction sumAction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {S : Finset (HeightOneSpectrum (𝓞 F))}
local notation "G" => L ≃ₐ[F] L
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "T" => primesAbove L (S : Set Pl)
local notation "Z" => Multiplicative ℤ

set_option maxHeartbeats 800000 in
theorem sUnit_herbrand (odd : Odd (Module.finrank F L))
    (unr : UnramifiedAway L (S : Set Pl)) : SUnitFormula unr := by
  intro g gen
  let R : Set Pl := S
  let _ : Fintype R := inferInstanceAs (Fintype ↥S)
  let _ : Fintype (primesAbove L R) := (finite_above (L := L) S.finite_toSet).fintype
  let q := Sum.map (underInfinity F L) (underPrime R L)
  let e := Sum.elim (fun _ : InfinitePlace F => 1) (fun v : R => placeDegree L v.val)
  have fibers : Fibers (L ≃ₐ[F] L) q e :=
    (infinite_fibers odd).join (finite_fibers (L := L) R)
  obtain ⟨v,inj,idx,act⟩ := family_exists (L := L) R
  have cn (u : InfinitePlace L ⊕ primesAbove L R → Z) :
      evaluate v (permNorm q e u) = augNorm unr (evaluate v u) :=
    (evaluate_norm fibers v (augmentedAction R) act u).trans (augNorm_prod unr _).symm
  have cd (u : InfinitePlace L ⊕ primesAbove L R → Z) :
      evaluate v (permDiff (MulAction.toPerm g⁻¹) u) = augDiff R g (evaluate v u) :=
    (evaluate_difference v g (augmentedAction R g) (act g) u).trans (augDiff_div g _).symm
  have h := permutation (fibers.orbits gen) (fun y => fibers.positive y) (evaluate v) inj cn cd
    (augNorm_zero unr gen) (augDiff_zero unr g)
  have eq : ∏ y, e y = ∏ v : ↥S, placeDegree L v.val := by
    rw [Fintype.prod_sum_type]
    simp only [e,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul]
    rfl
  rw [augNorm_order unr gen,augDiff_order,eq] at h
  exact h

variable [IsCyclic (L ≃ₐ[F] L)]
theorem sUnit_norm_index (odd : Odd (Module.finrank F L)) (pr : PrincipalAway (S : Set Pl))
    (unr : UnramifiedAway L (S : Set Pl)) :
    (sNorm unr).range.index * Module.finrank F L = ∏ v : ↥S, placeDegree L v.val :=
  sUnit_norm_order pr unr (sUnit_herbrand odd unr)

end
end ACSP.SquareClasses
