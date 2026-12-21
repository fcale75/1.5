import ACSP.SwanAtPrimes

/-! # Recovering the determinant from residual traces at degree-one places -/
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

def TraceAtPrimes (π : order (PadicAlgCl 2) →+* k)
    (ρ : Galois F →* GL (Fin 2) K) (σ : Galois F →* GL (Fin 2) k) : Prop :=
  ∀ᶠ v in cofinite, AtOdd.degreeOne v →
    Reduces π (ρ ((R).frob v)).val.trace (σ ((R).frob v)).val.trace

theorem TraceAtPrimes.all (h : TraceAtPrimes π ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant σ) (g : Galois F) : Reduces π (ρ g).val.trace (σ g).val.trace := by
  let M := integralModel ρ ct
  have near := ((M.modRep_lc π).eventually_eq g).and (lc.eventually_eq g)
  have exc := (mem_cofinite.mp h).image below
  obtain ⟨t,⟨v,hv,out,conj⟩,ht,hs⟩ := (degree_one_dense F _ exc).inter_nhds_nonempty near
  have good : Reduces π (ρ (frobeniusAt v)).val.trace (σ (frobeniusAt v)).val.trace := by
    by_contra bad
    exact out ⟨v,fun ok => bad (ok hv),rfl⟩
  have val : Reduces π (ρ t).val.trace (σ t).val.trace := by
    rw [TwoLines.trace_eq (ρ.map_isConj conj.symm),TwoLines.trace_eq (σ.map_isConj conj.symm)]
    exact good
  have tm := (M.reduces π t).1
  rw [ht] at tm
  rw [hs] at val
  rw [val.unique tm]
  exact (M.reduces π g).1

omit [CharP k 2] in
theorem det_times_trace (A B : Matrix (Fin 2) (Fin 2) k) :
    A.det * B.trace = A.trace * (A * B).trace - (A * A * B).trace := by
  simp only [Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

omit [CharP k 2] in
theorem det_of_traces {G : Type} [Group G] {α β : G →* GL (Fin 2) k}
    (eq : ∀ g, (α g).val.trace = (β g).val.trace)
    {x : G} (nz : (β x).val.trace ≠ 0) (g : G) : (α g).val.det = (β g).val.det := by
  apply mul_right_cancel₀ nz
  rw [← eq x,det_times_trace,eq x,det_times_trace,eq g,
    ← Units.val_mul,← map_mul,← Units.val_mul,← map_mul,← Units.val_mul,← map_mul,
    eq (g*x),eq (g*g*x)]
  simp only [map_mul,Units.val_mul]

theorem TraceAtPrimes.polynomial (h : TraceAtPrimes π ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant σ) {x : Galois F} (nz : (σ x).val.trace ≠ 0) :
    ReductionAtPrimes π ρ σ := by
  let M := integralModel ρ ct
  have eq (g : Galois F) : (M.modRep π g).val.trace = (σ g).val.trace :=
    (M.reduces π g).1.unique (h.all ct lc g)
  apply Eventually.of_forall
  intro v _
  exact ⟨h.all ct lc _,by rw [← det_of_traces eq nz]; exact (M.reduces π _).2⟩

end
end ACSP.FiniteIdeles
