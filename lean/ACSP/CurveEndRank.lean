import ACSP.CubicPowerInputs
import ACSP.CurveEntryAction

/-! # Integral dependence of an elliptic endomorphism on the four quaternion units -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Hermitian.QuaternionModel.Hamilton ProjectivePair.Cech PicardSystem
open AlgebraicGeometry CategoryTheory MonObj Module
open scoped Classical Quaternion
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    (u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
set_option maxHeartbeats 2400000

theorem multiple_of_rank_four {M : Type} [AddCommGroup M]
    (rank : Module.rank ℤ M ≤ 4) (iota : ℍ[ℤ] →ₗ[ℤ] M)
    (inj : Function.Injective iota) (f : M) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ r, iota r = n • f := by
  let T : (ℍ[ℤ] × ℤ) →ₗ[ℤ] M :=
    iota.coprod (-LinearMap.toSpanSingleton ℤ M f)
  have bad : ¬ Function.Injective T := by
    intro h
    have b := (T.rank_le_of_injective h).trans rank
    rw [rank_prod,QuaternionAlgebra.rank_eq_four,rank_self,Cardinal.lift_id,Cardinal.lift_id] at b
    norm_num at b
  rw [injective_iff_map_eq_zero] at bad
  push Not at bad
  obtain ⟨⟨r,m⟩,e,ne⟩ := bad
  have h : iota r = m • f := eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact e)
  have nz : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact ne (Prod.ext (inj (h.trans (map_zero iota).symm)) rfl)
  refine ⟨m.natAbs,Int.natAbs_ne_zero.mpr nz,?_⟩
  rcases Int.natAbs_eq m with pos|neg
  · exact ⟨r,by rw [h, pos, natCast_zsmul,Int.natAbs_natCast]⟩
  exact ⟨-r,by rw [map_neg,h,neg,neg_smul,neg_neg,natCast_zsmul,Int.natAbs_neg,Int.natAbs_natCast]⟩

/-- The endomorphisms on geometric points induced by morphisms of the curve. -/
def curveEnd : Subring (AddMonoid.End (Points k)) where
  carrier := {f | ⇑f ∈ pointMaps u u}
  zero_mem' := (pointMaps u u).zero_mem
  add_mem' := fun {a b} ha hb => (pointMaps u u).add_mem ha hb
  neg_mem' := fun {a} ha => (pointMaps u u).neg_mem ha
  one_mem' := ⟨𝟙 _,fun _ => Category.comp_id _⟩
  mul_mem' := by
    rintro a b ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨h ≫ g,fun x => by rw [← Category.assoc,hh,hg]; rfl⟩

variable {u} {C : Type} [AddCommGroup C] {R : PicardSystem E.left C}
    (O : OriginClass u R) (w : Omega k)

omit [IsAlgClosed k] in
theorem curveEnd.integral (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism) (r : ℍ[ℤ]) : w.integral r ∈ curveEnd u :=
  O.act_on_map u w left right (a := id) ⟨𝟙 _,fun _ => Category.comp_id _⟩ r

theorem curveEnd.entry (left : O.realizes w.left.endomorphism)
    (right : O.realizes w.right.endomorphism) (rank : Module.rank ℤ (curveEnd u) ≤ 4)
    (f : curveEnd u) : ∃ a, curveEntry w f.val a := by
  let i := w.integral.toLinearMap.codRestrict (curveEnd u).toAddSubgroup.toIntSubmodule
    (curveEnd.integral O w left right)
  have inj : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    exact fun _ e => faithful_integral w (congrArg Subtype.val e)
  obtain ⟨n,hn,r,eq⟩ := multiple_of_rank_four rank i inj f
  refine ⟨(n : ℚ)⁻¹ • integerQuaternion r,n,hn,r,?_,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]
  have he : w.integral r = n • f.val := congrArg Subtype.val eq
  intro x
  rw [he]
  exact (map_nsmul f.val n x).symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
