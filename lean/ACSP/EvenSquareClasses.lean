import ACSP.FiniteRatios

/-!
# Finiteness of the square classes with even valuations outside S

For the empty set, the square root of the principal ideal is
classified up to a principal factor by its ideal class. A quotient
in the same class is a unit times a square. A finite S contributes
at most one parity bit per place.
-/
namespace ACSP.SquareClasses
open FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors
noncomputable section

variable {R K C : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [CommGroup C]

def evenAway (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) : Set Kˣ :=
  {x | ∀ v, v ∉ S → Even (v.valuationOfNeZero x).toAdd}

omit [IsDedekindDomain R] in
theorem principal_one (x : Kˣ) (h : toPrincipalIdeal R K x = 1) :
    ∃ u : Rˣ, Units.map (algebraMap R K).toMonoidHom u = x := by
  have lift (y : Kˣ) (eq : toPrincipalIdeal R K y = 1) :
      ∃ a, algebraMap R K a = y.val := by
    apply (FractionalIdeal.mem_one_iff R⁰).mp
    have e := congrArg Units.val eq
    rw [coe_toPrincipalIdeal,Units.val_one] at e
    rw [← e]
    exact mem_spanSingleton_self _ _
  obtain ⟨a,ha⟩ := lift x h
  obtain ⟨b,hb⟩ := lift x⁻¹ (by rw [map_inv,h,inv_one])
  have ab : a*b = 1 := IsFractionRing.injective R K (by rw [map_mul,ha,hb,map_one]; exact x.val_inv)
  exact ⟨⟨a,b,ab,(mul_comm b a).trans ab⟩,Units.ext ha⟩

omit [IsDedekindDomain R] in
theorem same_class {x y : Kˣ} {I J : (FractionalIdeal R⁰ K)ˣ}
    (hx : I^2 = toPrincipalIdeal R K x) (hy : J^2 = toPrincipalIdeal R K y)
    (eq : QuotientGroup.mk' (toPrincipalIdeal R K).range I =
      QuotientGroup.mk' (toPrincipalIdeal R K).range J) :
    ∃ (u : Rˣ) (z : Kˣ), x⁻¹*y = Units.map (algebraMap R K).toMonoidHom u * z^2 := by
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp eq
  have one : toPrincipalIdeal R K (x⁻¹*y / z^2) = 1 := by
    rw [map_div,map_mul,map_inv,map_pow,hz,mul_pow,inv_pow,hx,hy,div_self']
  obtain ⟨u,hu⟩ := principal_one _ one
  exact ⟨u,z,by rw [hu,div_mul_cancel]⟩

variable [Group.FG Rˣ] [Finite (ClassGroup R)]

theorem finite_even (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [Group.FG Rˣ] [Finite (ClassGroup R)]
    (χ : Kˣ →* C) (sq : ∀ x, χ x ^ 2 = 1) :
    (χ '' evenAway (R := R) K ∅).Finite := by
  let P := toPrincipalIdeal R K
  let _ : Finite ((FractionalIdeal R⁰ K)ˣ ⧸ P.range) :=
    Finite.of_surjective (ClassGroup.equiv (R := R) K) (ClassGroup.equiv K).surjective
  let f := χ.comp (Units.map (algebraMap R K).toMonoidHom)
  have fin := finite_exponent_two f (fun u => sq _)
  choose I hI using fun x : evenAway (R := R) K ∅ =>
    principal_root x.val (fun v => x.property v (Set.notMem_empty _))
  apply finite_by_ratio (fun x => QuotientGroup.mk' P.range (I x)) fin
  intro x y eq
  obtain ⟨u,z,hz⟩ := same_class (hI x) (hI y) eq
  refine ⟨u,?_⟩
  rw [← map_inv,← map_mul,hz,map_mul,map_pow,sq,mul_one]
  rfl

theorem finite_away (χ : Kˣ →* C) (sq : ∀ x, χ x ^ 2 = 1)
    {S : Set (HeightOneSpectrum R)} (fin : S.Finite) :
    (χ '' evenAway K S).Finite := by
  let _ := fin.fintype
  let label (x : evenAway K S) (v : S) := (v.val.valuationOfNeZero x.val).toAdd % 2
  let bit (x : evenAway K S) (v : S) : Fin 2 :=
    ⟨(label x v).toNat,by unfold label; omega⟩
  apply finite_by_ratio bit (finite_even R χ sq)
  intro x y eq
  refine ⟨x.val⁻¹ * y.val,?_,by rw [map_mul,map_inv]⟩
  intro v _
  rw [map_mul,map_inv,toAdd_mul,toAdd_inv]
  by_cases h : v ∈ S
  · have e := congrArg Fin.val (congrFun eq ⟨v,h⟩)
    change (label x ⟨v,h⟩).toNat = (label y ⟨v,h⟩).toNat at e
    unfold label at e
    rw [add_comm,← sub_eq_add_neg,even_iff_two_dvd]
    apply Int.modEq_iff_dvd.mp
    have a := congrArg (fun n : ℕ => (n:ℤ)) e
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (2:ℤ) ≠ 0))] at a
    exact a
  exact (x.property v h).neg.add (y.property v h)

end
end ACSP.SquareClasses
