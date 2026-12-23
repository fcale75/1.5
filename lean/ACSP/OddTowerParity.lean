import ACSP.OddTowerConductors
import ACSP.ParityInputs
import ACSP.HilbertSteinberg
import ACSP.PadicComplexIso

/-! # Odd transfer as a consequence of the inputs for Theorem B -/
namespace ACSP.Arithmetic.TheoremB
open NumberField IsDedekindDomain Hermitian Hermitian.QuaternionModel FiniteIsometries
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}

theorem place_over_two (F : Type) [Field F] [NumberField F] :
    ∃ v : Balls.Place F, (2 : 𝓞 F) ∈ v.asIdeal := by
  let p := Ideal.span {(2 : ℤ)}
  have hp : p.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (by norm_num; decide)
  obtain ⟨Q,_,hQ,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p
    (⊥ : Ideal (𝓞 F)) (by rw [Ideal.under_bot]; exact bot_le)
  have two : (2 : ℤ) ∈ Q.under ℤ := by
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  have mem : (2 : 𝓞 F) ∈ Q := by
    change algebraMap ℤ (𝓞 F) 2 ∈ Q at two
    simpa using two
  refine ⟨⟨Q,hQ,?_⟩,mem⟩
  intro e
  rw [e,Ideal.mem_bot] at mem
  exact two_ne_zero mem

theorem split_odd_hamilton (ha : B.a = -1) (hb : B.b = -1) : B.splitAway := by
  intro v odd div
  unfold divisionAt Local at div
  rw [ha,hb,map_neg,map_one] at div
  exact odd ((LocalHamilton.at_place v).mp div).1

set_option maxHeartbeats 3200000 in
theorem ParityInputs.odd_transfer (parity : ParityInputs F)
    (hd : B.definite) (sp : B.splitAway) (law : B.NormTheorem) :
    OddTowerTransfer (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) := by
  obtain ⟨v,two⟩ := place_over_two F
  obtain ⟨C,S,_,_,_,transfer⟩ := parity v two
  obtain ⟨forms,ll,a,jl,tr,_,sph,_,_,nv,cond,gal⟩ := transfer B hd sp law
  obtain ⟨ι⟩ := ClassSet.padic_complex 2
  refine ⟨forms,ll,a,ι,tr.odd,sph,nv,cond,?_⟩
  intro π m
  obtain ⟨ρ,ct,odd,_⟩ := gal ι π m
  exact ⟨ρ,ct,odd⟩

end ACSP.Arithmetic.TheoremB
