import ACSP.DualReturnPair

/-! # The kernel at level pⁿ is the annihilator of the image of A[pⁿ] -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

variable [Fintype J] [IsAlgClosed k] {p n : ℕ} [Fact p.Prime] (odd : Odd p)
    {P : J → Points k}

theorem annihilate_component (h : p^n • P = 0) (e : q.dualReturn P = 0)
    (v : OddPlace F) (z : Vec I (FieldAt v)) (a : p^n • z ∈ standardGroup v) :
    sumPair odd n P (q.isogeny.toPower (q.component v z)) = 0 := by
  by_cases eq : v.p = p
  · subst p
    let y : standardGroup v := ⟨_,a⟩
    have t : q.part v n y = q.component v z := by
      change q.component v (((v.p : FieldAt v)^n)⁻¹ • (v.p^n • z)) = _
      rw [← Nat.cast_smul_eq_nsmul (FieldAt v),Nat.cast_pow,
        inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr v.prime.ne_zero))]
    have D := q.dual_at v h y
    rw [t,e] at D
    exact D.symm
  obtain ⟨m,b⟩ := v.clear_vector z
  have h1 : p^n • q.component v z = 0 := by rw [← map_nsmul,q.component_zero]; exact a
  have h2 : v.p^m • q.component v z = 0 := by rw [← map_nsmul,q.component_zero]; exact b
  have co := ((Nat.coprime_primes v.prime (Fact.out : p.Prime)).mpr eq).pow m n
  have dv : addOrderOf (q.component v z) ∣ 1 := by
    rw [← co.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2) (addOrderOf_dvd_of_nsmul_eq_zero h1)
  have t : q.component v z = 0 := by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp dv)
  rw [t,map_zero,sumPair_zero odd h]

theorem dual_orthogonal (h : p^n • P = 0) :
    q.dualReturn P = 0 ↔
      ∀ x : X, p^n • x = 0 → sumPair odd n P (q.isogeny.toPower x) = 0 := by
  constructor
  · intro e x hx
    obtain ⟨s,z,hz,rfl⟩ := q.decompose (p^n) odd.pow x hx
    rw [map_sum]
    clear hx
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,sumPair_zero odd h]
    | @insert i s hi ih =>
      have kill (v : OddPlace F) (hv : v ∈ insert i s) :
          p^n • q.isogeny.toPower (q.component v (z v)) = 0 := by
        rw [← map_nsmul,← map_nsmul,(q.component_zero _ _).mpr (hz v hv),map_zero]
      have tail : p^n • (∑ v ∈ s, q.isogeny.toPower (q.component v (z v))) = 0 := by
        rw [Finset.smul_sum]
        exact Finset.sum_eq_zero fun v hv => kill v (Finset.mem_insert_of_mem hv)
      have a := Finset.mem_insert_self i s
      rw [Finset.sum_insert hi,sumPair_add odd h (kill i a) tail,
        q.annihilate_component odd h e i _ (hz i a),zero_add]
      exact ih (fun v hv => hz v (Finset.mem_insert_of_mem hv))
  intro f
  funext v
  by_cases eq : v.p = p
  · subst p
    apply AddMonoidHom.ext
    intro y
    rw [q.dual_at v h]
    exact f _ (q.part_top v n y)
  exact q.dual_away v eq h

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
