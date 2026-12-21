import ACSP.SplitRayImage

/-! # The binary norm principle from finite-order reciprocity -/
namespace ACSP.FiniteIdeles
noncomputable section

open NumberField IsDedekindDomain Filter Topology TwoLines
open Arithmetic.FiniteIsometries.AtOdd
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "P" => arithmeticPrimes F
variable {a : Fˣ} {ε : Quadratic (Galois F)} {q : HeightOneSpectrum (𝓞 F)}

theorem split_prescription (cft : ClassFieldTheory (P)) : QuadraticForms.SplitPrescription F := by
  intro d q ns S hq x
  have nd : d ≠ 0 := fun h => ns (by rw [h,map_zero]; exact IsSquare.zero)
  obtain ⟨ε,root,lc⟩ := sign_of_square (Ω := AlgebraicClosure F) (Units.mk0 d nd)
  have move := local_change (q := q) cft root lc ns
  let χ := QuotientGroup.mk' (squareRay (S : Set Pl))
  obtain ⟨fin,sm⟩ := squareRay.quotient S.finite_toSet
  obtain ⟨η,hη,units,uniform⟩ := cft (A := Ad ⧸ squareRay (S : Set Pl)) χ fin sm
    (fun a ha => squareRay.positive (S := (S : Set Pl)) a ha)
  obtain ⟨z,hz,im⟩ := correct_sign (units q) (uniform q) move
    (prescribe_image S x units uniform)
  obtain ⟨v,hv,split,hit⟩ := hit_split cft root lc hη im S.finite_toSet
  obtain ⟨π,hπ,eq⟩ := uniform v
  have mem : π * (prescribe S x * z) ∈ squareRay (S : Set Pl) := by
    apply (QuotientGroup.eq_one_iff _).mp
    change χ _ = 1
    rw [map_mul,← eq,hit]
    exact inv_mul_cancel _
  obtain ⟨_,⟨b,hb,rfl⟩,u,hu,e⟩ := Subgroup.mem_sup.mp mem
  have eb : (data F).δ b = π * (prescribe S x * z) * u⁻¹ := by rw [← e,mul_inv_cancel_right]
  refine ⟨v,hv,split,b,hb,?_,?_⟩
  · intro w ins ne
    have away : component w π = 1 := Units.ext (hπ.1 w (by rintro rfl; contradiction))
    have corr : component w z = 1 := Units.ext (hz w ne)
    change IsSquare (component w ((data F).δ b) * (x w)⁻¹)
    rw [eb,map_mul,map_mul,map_mul,map_inv,away,one_mul,corr,mul_one,
      prescribe_inside S x w ins,mul_comm (x w),mul_inv_cancel_right]
    exact (hu.2 w ins).inv
  intro w out ne
  have nq : w ≠ q := by rintro rfl; contradiction
  apply (SquareClasses.ord_eq w b).mpr
  rw [← agrees]
  change val w ((data F).δ b) = 1
  rw [eb,map_mul,map_mul,map_mul,map_inv,prescribe_outside S x w out,
    hz.outside w nq,hπ.1.outside w ne,(units_iff _).mp hu.1 w,inv_one,one_mul,one_mul,one_mul]

theorem binary_reciprocity (cft : ClassFieldTheory (P)) : QuadraticForms.BinaryPrinciple F :=
  QuadraticForms.binary_from_split (split_prescription cft)

end
end ACSP.FiniteIdeles

