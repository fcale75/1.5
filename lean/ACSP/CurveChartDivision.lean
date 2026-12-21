import ACSP.CurveOriginChart

/-! # Divisibility by t for arbitrary germs vanishing at the origin -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
open HamiltonCurve
namespace OriginChart
variable [CharP k 2] {c : Points k → (Spec (CommRingCat.of k) ⟶ X)}
    (H : OriginChart p c L)


theorem divide_coeff (rat : c 0 ≫ p = 𝟙 _) (i : U ≤ H.B) (hu : origin (c 0) ∈ U)
    (a : Γ(X,U)) (zero : value (c 0) hu a = 0) :
    ∃ V : X.Opens, ∃ j : V ≤ U, origin (c 0) ∈ V ∧
      X.presheaf.map (homOfLE (j.trans (i.trans H.inside))).op H.t ∣
        X.presheaf.map (homOfLE j).op a := by
  obtain ⟨f,j,hf⟩ := H.aff.exists_basicOpen_le (V := U) ⟨_,hu⟩ H.mem
  let V := X.basicOpen f
  let r := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  let b := X.presheaf.map (homOfLE j).op a
  obtain ⟨n,z,hz⟩ := exists_eq_pow_mul_of_isAffineOpen X H.W H.aff f b
  have eq : r z = r f ^ n * b := hz
  have van : value (c 0) H.mem z = 0 := by
    have e : value (c 0) (U := V) hf (r z) = 0 := by
      rw [eq,map_mul]
      unfold b
      rw [restrict_value,zero,mul_zero]
    exact (restrict_value (c 0) (X.basicOpen_le f) hf z).symm.trans e
  have unit : IsUnit (r (1+H.w)) := unit_on_smaller _ (j.trans (i.trans H.small))
  have div := parameter (scalars p H.W) (value (c 0) H.mem) r H.t H.w H.gen H.cubic unit
    (RationalValue.constant _ rat H.mem) H.zeroT H.zeroW z van
  rw [eq] at div
  have uf : IsUnit (r f) := unit_on_smaller f le_rfl
  exact ⟨V,j,hf,(uf.pow n).dvd_mul_left.mp div⟩

end OriginChart
end
end ACSP.Inversion.ProjectivePair.Cech
