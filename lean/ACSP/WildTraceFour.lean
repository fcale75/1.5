import ACSP.FiniteTracePrecision
import ACSP.SwanAtPrimes
import ACSP.WildFinite

/-! # One trace modulo four detects an element of wild inertia

For a matrix of odd order, trace two modulo two implies scalar action.
For a scalar d the trace is 2d. One more factor of two detects whether
d is one, even when every residual trace vanishes. -/
namespace ACSP.LocalGroups.TracePrecision
open Matrix Hecke OddDivision FiniteIdeles NumberField IsDedekindDomain
open QuadraticForms Arithmetic.FiniteIsometries
noncomputable section
local notation "O" => order (PadicAlgCl 2)

theorem odd_identity_four {A : GL (Fin 2) O}
    (ord : ∃ m : ℕ, Odd m ∧ A^m = 1) :
    reduce 2 A.val.trace = 2 ↔ A = 1 := by
  refine ⟨fun h => ?_,fun h => by simp [h,map_ofNat]⟩
  rw [← map_ofNat (reduce 2) 2] at h
  obtain ⟨x,eq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  change A.val.trace - 2 = (2:O)^2 * x at eq
  let k := AlgebraicClosure (ZMod 2)
  let π : O →+* k := (padic_reduction 2).choose
  have zero : π A.val.trace = 0 := by
    rw [sub_eq_iff_eq_add.mp eq,map_add,map_mul,map_pow,map_ofNat,
      (CharTwo.two_eq_zero : (2:k) = 0)]
    norm_num
  obtain ⟨d,hd⟩ := Inertia.scalar_of_odd_order π _ zero ord
  obtain ⟨n,hn,pow⟩ := ord
  have dp : d^n = 1 := by
    have e := congrArg (fun a : GL (Fin 2) O => a.val 0 0) pow
    simpa only [Units.val_pow_eq_pow_val,hd,smul_pow,one_pow,Matrix.smul_apply,
      one_apply_eq,smul_eq_mul,mul_one,Units.val_one] using e
  have nz : (n:k) ≠ 0 := by
    obtain ⟨m,rfl⟩ := hn
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,(CharTwo.two_eq_zero : (2:k) = 0),
      zero_mul,zero_add,Nat.cast_one]
    exact one_ne_zero
  have de : d - 1 = 2*x := by
    rw [hd,trace_fin_two] at eq
    simp only [Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one] at eq
    apply mul_left_cancel₀ (two_ne_zero : (2:O) ≠ 0)
    linear_combination eq
  have red : π d = 1 := by
    rw [sub_eq_iff_eq_add.mp de,map_add,map_mul,map_one,map_ofNat,
      (CharTwo.two_eq_zero : (2:k) = 0),zero_mul,zero_add]
  exact Units.ext (by rw [hd,Balls.odd_root π nz dp red,one_smul,Units.val_one])

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
local notation "R" => quadraticReciprocity F

theorem wild_four (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (M : Hecke.IntegralModel ρ) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    {g : Galois F} (hg : g ∈ (R).wild v) : value 2 M g = 2 ↔ ρ g = 1 := by
  obtain ⟨n,hn,h⟩ := residual_wild_order (below_prime v) (odd_below odd) (below_mem v) ct ⟨g,hg⟩
  have e : M.τ g ^ n = 1 := by
    rw [← _root_.map_pow,← MonoidHom.mem_ker,M.kernel,MonoidHom.mem_ker,_root_.map_pow]
    exact h
  rw [value,odd_identity_four ⟨n,hn,e⟩,← MonoidHom.mem_ker,M.kernel,MonoidHom.mem_ker]

end
end ACSP.LocalGroups.TracePrecision
