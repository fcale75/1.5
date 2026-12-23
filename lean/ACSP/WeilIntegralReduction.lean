import ACSP.SchwartzSignDescent
import ACSP.ReduceParameter
import ACSP.AxisDilation

/-! # Identification with the reduction of any integral metaplectic action -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest
noncomputable section
variable {R k I P G : Type} [CommRing R] [Field k] [Algebra R k]
    [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {χ : Multiplicative P →* Rˣ} (lc : IsLocallyConstant (fun x : P => χ (.ofAdd x)))

omit [DecidableEq I] in
def integralS (v : Vec I P) (t : P) (f : LatticeTest R (I → P)) : LatticeTest R (I → P) := by
  let e := Homeomorph.subRight (v ∘ Sum.inr)
  let u := fun x => χ (.ofAdd (t + (v ∘ Sum.inl) ⬝ᵥ (x - (2:P)⁻¹ • (v ∘ Sum.inr))))
  have l : IsLocallyConstant u := lc.comp_continuous (continuous_const.add
    (continuous_const.dotProduct (continuous_id.sub continuous_const)))
  have a := (l.comp Units.val).mul (f.property.1.comp_continuous e.continuous)
  refine ⟨_,a,(e.isCompact_preimage.mpr f.property.2).of_isClosed_subset
    (a.isOpen_fiber 0).isClosed_compl ?_⟩
  intro x hx h
  apply hx
  change f.val (e x) = 0 at h
  exact mul_eq_zero_of_right _ h

omit [DecidableEq I] in
theorem reduce_integralS (v : Vec I P) (t : P) (f : LatticeTest R (I → P)) :
    residueMap R k _ (integralS lc v t f) =
      S (reduce_lc (algebraMap R k) lc) v t (residueMap R k _ f) := by
  apply Subtype.ext
  funext x
  exact map_mul (algebraMap R k)
    (χ (.ofAdd (t + (v ∘ Sum.inl) ⬝ᵥ (x - (2:P)⁻¹ • (v ∘ Sum.inr))))).val
    (f.val (x - (v ∘ Sum.inr)))

variable [Group G] (p : G →* GroupSp I P)
    (π : G →* LatticeTest R (I → P) ≃ₗ[R] LatticeTest R (I → P))

structure IntegralAction : Prop where
  onto : Function.Surjective p
  sign : ∀ g, p g = 1 → ∀ f, π g f = f ∨ π g f = -f
  covariance : ∀ g v t f, π g (integralS lc v t f) = integralS lc (act (p g) v) t (π g f)

variable [CharP k 2] [CharZero P] [LocallyCompactSpace P] [TotallyDisconnectedSpace P]
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P}

set_option maxHeartbeats 1500000
theorem Covariant.integral (sur : Function.Surjective (algebraMap R k))
    (nt : ∃ t, reduce (algebraMap R k) χ (.ofAdd t) ≠ 1)
    (h : Covariant (reduce_lc (algebraMap R k) lc) ω) (lift : IntegralAction lc p π)
    (g : G) (f : LatticeTest R (I → P)) :
    ω (p g) (residueMap R k _ f) = residueMap R k _ (π g f) := by
  obtain ⟨ν,desc⟩ := descend sur π p lift.onto lift.sign
  have cov : Covariant (reduce_lc (algebraMap R k) lc) ν := by
    intro a v t
    obtain ⟨b,rfl⟩ := lift.onto a
    apply LinearEquiv.ext
    intro y
    obtain ⟨u,rfl⟩ := residue_onto sur y
    rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,← reduce_integralS lc,desc,desc,
      lift.covariance,reduce_integralS lc]
  obtain ⟨φ,one⟩ := Axis.exists_test_one k (I → P)
  rw [h.unique cov nt φ one]
  exact desc g f

end
end ACSP.Sp.Parameter
