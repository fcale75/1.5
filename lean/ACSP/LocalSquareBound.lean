import ACSP.UnitSquareBound

/-! # Passing from local units to the multiplicative group -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
open IsLocalRing IsDiscreteValuationRing LocalGroups
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
variable (v : HeightOneSpectrum (𝓞 F))
local notation "O" => (v.adicCompletionIntegers F)
local notation "L" => (v.adicCompletion F)

def localValue : Lˣ →* Multiplicative ℤ := (val v).comp (atOnePlace v)

theorem localValue_one (x : Lˣ) : localValue v x = 1 ↔ Valued.v x.val = 1 := by
  rw [← WithZero.coe_inj,localValue,MonoidHom.comp_apply,coe_val,← component_val,
    atOnePlace_same,WithZero.coe_one]

def completedUnits : Oˣ ≃* (localValue v).ker := by
  let f := Units.map (algebraMap O L).toMonoidHom
  have ker (x : Oˣ) : f x ∈ (localValue v).ker :=
    (localValue_one v _).mpr (adicCompletionIntegers.isUnit_iff_valued_eq_one.mp x.isUnit)
  refine MulEquiv.ofBijective (f.codRestrict _ ker) ⟨?_,?_⟩
  · exact fun _ _ h => Units.ext (Subtype.ext (congrArg (fun z : (localValue v).ker =>
      z.val.val) h))
  intro y
  have h := (localValue_one v _).mp (MonoidHom.mem_ker.mp y.property)
  let z : O := ⟨y.val.val,h.le⟩
  have u : IsUnit z := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h
  exact ⟨u.unit,Subtype.ext (Units.ext rfl)⟩

set_option maxHeartbeats 650000 in
theorem local_square_bound :
    Finite (Classes L) ∧ Nat.card (Classes L) ≤ 2 ^ (2 + twoWeight v) := by
  have : CharZero O := (algebraMap O L).charZero
  obtain ⟨π,hp⟩ := exists_irreducible O
  have nonzero : ∃ x, localValue v x ≠ 1 := by
    have ne : π.val ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
    refine ⟨Units.mk0 π.val ne,fun h => hp.not_isUnit ?_⟩
    rw [localValue_one] at h
    exact adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr h
  have := LocalHamilton.henselian v
  have := principal_finite v (mul_ne_zero (mul_ne_zero two_ne_zero hp.ne_zero) two_ne_zero)
  have := principal_finite v (two_ne_zero : (2:O) ≠ 0)
  obtain ⟨pos,bd⟩ := unit_bound hp
  rw [two_order v] at bd
  suffices h : 0 < modSquares Lˣ ∧ modSquares Lˣ ≤ 2 ^ (2 + twoWeight v) from
    ⟨Nat.finite_of_card_ne_zero h.1.ne',h.2⟩
  rw [cyclic_step (localValue v) nonzero,← modSquares_congr (completedUnits v),pow_add]
  constructor
  · positivity
  omega

end
end ACSP.QuadraticForms
