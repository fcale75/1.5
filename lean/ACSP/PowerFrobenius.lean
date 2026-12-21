import ACSP.RealPowerDescent

/-!
# Frobenius and local powers

The stabilizers of the different roots need not be equal. Their
finite union is closed, and a local root puts the whole conjugacy
class of the chosen Frobenius in that union.
-/
namespace ACSP.FiniteIdeles.FrobeniusPlaces
open NumberField IsDedekindDomain HeightOneSpectrum Filter Polynomial
noncomputable section
variable {F : Type} [Field F] [NumberField F] (P : FrobeniusPlaces F)
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem local_root {m : ℕ} (hm : m ≠ 0) {a : F} (v : Pl)
    {y : v.adicCompletion F} (hy : y^m = algebraMap F (v.adicCompletion F) a) :
    ∃ x : Ω, x^m = algebraMap F Ω a ∧ P.frob v x = x := by
  let j := algebraMap (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
  let f : Polynomial Ω := X^m - C (algebraMap F Ω a)
  have h : (f.map (P.embed v)).IsRoot (j y) := by
    rw [Polynomial.IsRoot.def]
    simp only [f,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eval_sub,eval_pow,
      eval_X,eval_C]
    rw [← map_pow,hy,P.base]
    exact sub_self _
  obtain ⟨x,hx⟩ := (IsAlgClosed.splits f).mem_range_of_isRoot
    (monic_X_pow_sub_C _ hm).ne_zero h
  refine ⟨x,(P.embed v).injective ?_,(P.embed v).injective ?_⟩
  · rw [map_pow,hx,← map_pow,hy,P.base]
  rw [P.action,hx]
  exact (P.lift v).commutes y

include P in
theorem fixed_roots {m : ℕ} (hm : m ≠ 0) {a : F}
    (h : ∀ᶠ v : Pl in cofinite, ∃ y : v.adicCompletion F,
      y^m = algebraMap F (v.adicCompletion F) a) (g : Galois F) :
    ∃ x : Ω, x^m = algebraMap F Ω a ∧ g x = x := by
  let R := {x : Ω | x^m = algebraMap F Ω a}
  have fin : R.Finite := by
    simpa only [R,Polynomial.IsRoot.def,eval_sub,eval_pow,eval_C,eval_X,sub_eq_zero] using
      finite_setOfPred_isRoot (monic_X_pow_sub_C (algebraMap F Ω a) hm).ne_zero
  let H (x : Ω) := MulAction.stabilizer (Galois F) x
  have cl : IsClosed (⋃ x ∈ R, (H x : Set (Galois F))) := fin.isClosed_biUnion
    (fun x _ => (H x).isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral x))
  suffices g ∈ ⋃ x ∈ R, (H x : Set (Galois F)) by
    obtain ⟨x,hx,e⟩ := Set.mem_iUnion₂.mp this
    exact ⟨x,hx,MulAction.mem_stabilizer_iff.mp e⟩
  apply (closure_minimal _ cl) (P.dense h g)
  rintro u ⟨v,⟨y,hy⟩,conj⟩
  obtain ⟨x,hx,fix⟩ := P.local_root hm v hy
  obtain ⟨s,e⟩ := isConj_iff.mp conj.symm
  refine Set.mem_iUnion₂.mpr ⟨s x,?_,MulAction.mem_stabilizer_iff.mpr ?_⟩
  · change (s x)^m = _
    rw [← map_pow,hx,s.commutes]
  change u (s x) = s x
  rw [← e, ← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply,fix]

include P in
theorem local_global [IsTotallyReal F] {a : F} (ha : a ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ᶠ v : Pl in cofinite, ∃ y : v.adicCompletion F,
      y^(2*n) = algebraMap F (v.adicCompletion F) a) : ∃ b : F, b^n = a := by
  obtain ⟨c,inv⟩ := conjugation (F := F)
  have ne : 2*n ≠ 0 := by omega
  exact power_descent ha hn c (inv _ ne) (P.fixed_roots ne h)

end
end ACSP.FiniteIdeles.FrobeniusPlaces
