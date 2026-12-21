import ACSP.TwoCosetBound
import ACSP.DivisionReduction
import ACSP.ParityApproximation
import ACSP.DimensionConstituents

/-! # Principal norm-one units and dimension at a division prime

For elements of even reduced-norm valuation, multiply by central
scalars to make them units of the order. Their reductions commute
in the finite residue field. Hence the commutator is a principal
unit of reduced norm one.
-/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open ClassSet Arithmetic.FiniteIsometries Module Weil
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D] [ProperSpace D]

theorem residue_commutes (x y : Dˣ) (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1) :
    (y*x)⁻¹ * (x*y) ∈ principalUnits D := by
  obtain ⟨k,field,_,π,ker⟩ := residue_field D
  let a : order D := ⟨x.val,hx.le⟩
  let b : order D := ⟨y.val,hy.le⟩
  have h : ‖x.val*y.val - y.val*x.val‖ < 1 :=
    (ker (a*b-b*a)).mp (by rw [map_sub,map_mul,map_mul,mul_comm,sub_self])
  have eq : ((y*x)⁻¹ * (x*y)).val - 1 =
      (y.val*x.val)⁻¹ * (x.val*y.val - y.val*x.val) := by
    rw [Units.val_mul,Units.val_inv_eq_inv_val,Units.val_mul,Units.val_mul,
      mul_sub,inv_mul_cancel₀ (mul_ne_zero y.ne_zero x.ne_zero)]
  change ‖((y*x)⁻¹ * (x*y)).val - 1‖ < 1
  rwa [eq,norm_mul,norm_inv,norm_mul,hx,hy,one_mul,inv_one,one_mul]

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
variable [StarRing D] [Algebra (v.adicCompletion F) D] (B : QuaternionModel (v.adicCompletion F) D)
    (norm : ∀ x, ‖x‖ = B.absolute x)

include norm in
omit [IsUltrametricDist D] [ProperSpace D] in
theorem scale_even_unit (x : Dˣ) (even : Even (parityVal v (B.normUnits x)).toAdd) :
    ∃ a : Dˣ, (∀ y : Dˣ, Commute a y) ∧ ‖(a*x).val‖ = 1 := by
  obtain ⟨n,hn⟩ := even
  obtain ⟨u,hu⟩ := parityVal_one v
  let t := u ^ (-n)
  have ht : (parityVal v t).toAdd = -n := by
    have one : parityVal v u = Multiplicative.ofAdd (1 : ℤ) := congrArg Multiplicative.ofAdd hu
    rw [show t = u ^ (-n) from rfl,map_zpow,one]
    change (-n) • (1:ℤ) = -n
    simp
  let a : Dˣ := Units.map (algebraMap (v.adicCompletion F) D).toMonoidHom t
  refine ⟨a,fun y => Units.ext (Algebra.commutes t.val y.val),?_⟩
  have ea : B.normUnits a = t^2 := Units.ext (B.nrd_field t.val)
  have val : parityVal v (B.normUnits (a*x)) = 1 := by
    rw [map_mul,ea,sq,map_mul,map_mul]
    change (parityVal v t).toAdd + (parityVal v t).toAdd + (parityVal v (B.normUnits x)).toAdd = (0:ℤ)
    rw [ht,hn]
    omega
  have e : Valued.v (B.normUnits (a*x)).val = 1 := by
    rw [← WithZero.coe_one,← val]
    exact (WithZero.coe_unzero _).symm
  have eq : ‖B.nrd (a*x).val‖ = 1 := Valued.toNormedField.norm_eq_one_iff.mpr e
  rw [norm,absolute,eq,Real.sqrt_one]

include norm in
theorem principal_commutes (x y : Dˣ) (hx : Even (parityVal v (B.normUnits x)).toAdd)
    (hy : Even (parityVal v (B.normUnits y)).toAdd) :
    (y*x)⁻¹ * (x*y) ∈ principalUnits D := by
  obtain ⟨a,ca,ha⟩ := scale_even_unit B norm x hx
  obtain ⟨b,cb,hb⟩ := scale_even_unit B norm y hy
  have h := residue_commutes _ _ ha hb
  have eq (u z g f : Dˣ) (c : Commute z g) : (u*g)*(z*f) = (u*z)*(g*f) := by
    rw [mul_assoc,← mul_assoc g,c.eq.symm,mul_assoc,mul_assoc]
  rwa [eq b a y x (ca y),eq a b x y (cb x),(ca b).eq,mul_inv_rev,
    mul_assoc,inv_mul_cancel_left] at h

variable [NormedStarGroup D] {E k M : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E] [CommGroup M]
    {π : Dˣ →* E ≃ₗ[k] E} {W : Submodule k E}

include norm in
omit [NormedStarGroup D] [CharZero k] in
theorem principal_bound (ν : Dˣ →* M)
    (st : Stable π W) (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W)
    (fixed : ∀ y ∈ W, ∀ d ∈ principalUnits D, ν d = 1 → π d y = y) :
    finrank k W ≤ 2 := by
  apply two_cosets_bound ((parityVal v).comp B.normUnits) st irr
  intro x y hx hy z hz
  have h := fixed z hz _ (principal_commutes B norm x y hx hy) (by
    rw [map_mul,map_inv,map_mul,map_mul,mul_comm (ν y),inv_mul_cancel])
  have e := congrArg (π (y*x)) h
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left,map_mul,map_mul,
    LinearEquiv.mul_apply,LinearEquiv.mul_apply] at e
  exact e

include norm in
theorem dimension_iff (ν : Dˣ →* M) (one : ∀ x, ν x = 1 → B.normUnits x = 1)
    (st : Stable π W) (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W)
    (op : IsOpen ((Shear.restrict π W st).ker : Set Dˣ))
    {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1) :
    finrank k W ≤ 2 ↔ ∀ y ∈ W, ∀ d ∈ principalUnits D, ν d = 1 → π d y = y := by
  constructor
  · intro dim y hy d hd nd
    have eq := principal_trivial B (Shear.restrict π W st) op dim odd small hd (one _ nd)
    exact congrArg (fun t : W ≃ₗ[k] W => (t ⟨y,hy⟩).val) eq
  intro fixed
  exact principal_bound B norm ν st irr fixed

end
end ACSP.OddDivision
