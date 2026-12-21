import ACSP.IntegralModelReduction

/-! # Residual Galois representations specified at degree-one places -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Matrix QuadraticForms
open Hecke Hecke.Wild OddDivision Arithmetic.FiniteIsometries
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
variable {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {σ : Galois F →* GL (Fin 2) k}

def ReductionAtPrimes (π : order (PadicAlgCl 2) →+* k)
    (ρ : Galois F →* GL (Fin 2) K) (σ : Galois F →* GL (Fin 2) k) : Prop :=
  ∀ᶠ v in cofinite, AtOdd.degreeOne v →
    ReducesPolynomial π (ρ ((R).frob v)) (σ ((R).frob v))

theorem ReductionAtPrimes.all (h : ReductionAtPrimes π ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant σ) (g : Galois F) : ReducesPolynomial π (ρ g) (σ g) := by
  let M := integralModel ρ ct
  have near := ((M.modRep_lc π).eventually_eq g).and (lc.eventually_eq g)
  have exc := (mem_cofinite.mp h).image below
  obtain ⟨t,⟨v,hv,out,conj⟩,ht,hs⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
  have good : ReducesPolynomial π (ρ (frobeniusAt v)) (σ (frobeniusAt v)) := by
    by_contra bad
    exact out ⟨v,fun ok => bad (ok hv),rfl⟩
  have det {A B : GL (Fin 2) k} (e : IsConj A B) : B.val.det = A.val.det := by
    obtain ⟨u,rfl⟩ := isConj_iff.mp e
    rw [Units.val_mul,det_mul,Units.val_mul,det_mul,mul_comm _ A.val.det,mul_assoc,
      ← det_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,det_one,mul_one]
  have val : ReducesPolynomial π (ρ t) (σ t) := by
    unfold ReducesPolynomial
    rw [TwoLines.trace_eq (ρ.map_isConj conj.symm),det_conjugate (ρ.map_isConj conj.symm),
      TwoLines.trace_eq (σ.map_isConj conj.symm),det (σ.map_isConj conj.symm)]
    exact good
  have tm := M.reduces π t
  rw [ht] at tm
  rw [hs] at val
  unfold ReducesPolynomial
  rw [val.1.unique tm.1,val.2.unique tm.2]
  exact M.reduces π g

end
end ACSP.FiniteIdeles
