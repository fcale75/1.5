import ACSP.OddTowerBlockModel
import ACSP.UnitSquareClasses
import ACSP.CompletedIntegers

/-! # Four explicit square classes at every odd place

Use 1 and a nonsquare unit, and multiply these by a uniformizer.
The first Boolean records valuation parity and the second records
the square class of the unit.
-/
namespace ACSP.Sp.PlaneTest
open NumberField IsDedekindDomain HeightOneSpectrum WithZero
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {k : Type} [Field k] {ψ : v.adicCompletion F → kˣ}
    (A : Parameter.Base (v.adicCompletionIntegers F).toSubring ψ)

def Represents {K : Type} [Field K] (a : Bool × Bool → Kˣ) : Prop :=
  (∀ b : K, b ≠ 0 → ∃ j t, t ≠ 0 ∧ b = (a j).val * t^2) ∧
  (∀ i j t, t ≠ 0 → (a i).val = (a j).val * t^2 → i = j)

local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

theorem split_parity {π : K} (p : Valued.v π = exp (-1 : ℤ))
    (b : K) (nb : b ≠ 0) :
    ∃ (i : Bool) (x : O) (s : K), IsUnit x ∧ s ≠ 0 ∧
      b = (if i then π else 1) * x.val * s^2 := by
  let d := log (Valued.v b)
  have e : Valued.v b = exp d := (exp_log (Valued.v.ne_zero_iff.mpr nb)).symm
  have np := Valued.v.ne_zero_iff.mp (p.symm ▸ exp_ne_zero : Valued.v π ≠ 0)
  let i := decide (d % 2 = 1)
  let t := if i then π else 1
  have nt : t ≠ 0 := by unfold t; split <;> simp [np]
  let s := π ^ (-(d + d%2)/2)
  have ns : s ≠ 0 := zpow_ne_zero (-(d + d%2)/2) np
  have ht : Valued.v t = exp (-(d%2)) := by
    by_cases h : d%2 = 1
    · simp [t,i,h,p]
    have z : d%2 = 0 := by omega
    simp [t,i,z]
  have ux : Valued.v (b/(t*s^2)) = 1 := by
    unfold s
    rw [map_div₀,map_mul,ht,map_pow,map_zpow₀,p,← exp_zsmul,zsmul_eq_mul,
      Int.cast_id,mul_neg_one,pow_two,← exp_add,← exp_add,e,← exp_sub,← exp_zero (M := ℤ)]
    congr 1
    omega
  let x : O := ⟨_,ux.le⟩
  refine ⟨i,x,s,adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr ux,ns,?_⟩
  change b = t * (b/(t*s^2)) * s^2
  field_simp

include A in
theorem four_classes : ∃ a : Bool × Bool → (K)ˣ, Represents a := by
  obtain ⟨π,p,_⟩ := LocalHamilton.uniformizer v
  obtain ⟨u,hu,ns,all⟩ := Gauss.two_classes A (O).mem_or_inv_mem
  have nu : u.val ≠ 0 := fun z => ns (z ▸ IsSquare.zero)
  have np : π.val ≠ 0 := Valued.v.ne_zero_iff.mp (p.symm ▸ exp_ne_zero : Valued.v π.val ≠ 0)
  have uv : Valued.v u.val = 1 := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp hu
  let a (i : Bool × Bool) : (K)ˣ := Units.mk0
    ((if i.1 then π.val else 1) * (if i.2 then u.val else 1))
    (mul_ne_zero (by split <;> simp [np]) (by split <;> simp [nu]))
  refine ⟨a,?_,?_⟩
  · intro b nb
    obtain ⟨i,x,s,hx,hs,rfl⟩ := split_parity v p b nb
    have nx : x.val ≠ 0 := fun e => hx.ne_zero (Subtype.ext e)
    rcases all x hx with h | h
    · obtain ⟨y,e⟩ := (isSquare_iff_exists_sq _).mp h
      have ny : y ≠ 0 := fun z => nx (by simp [e,z])
      refine ⟨(i,false),y*s,mul_ne_zero ny hs,?_⟩
      simp [a,e,mul_pow,mul_assoc]
    obtain ⟨y,e⟩ := (isSquare_iff_exists_sq _).mp h
    have ny : y ≠ 0 := fun z => mul_ne_zero nx nu (by simp [e,z])
    refine ⟨(i,true),y/u.val*s,mul_ne_zero (div_ne_zero ny nu) hs,?_⟩
    simp only [a,Units.val_mk0,↓reduceIte,mul_pow,div_pow,← e]
    field_simp
  rintro ⟨i,j⟩ ⟨l,r⟩ t nt eq
  have par : i = l := by
    have val := congrArg Valued.v eq
    have et := (exp_log (Valued.v.ne_zero_iff.mpr nt)).symm
    have va (b c : Bool) : Valued.v (a (b,c)).val = exp (if b then (-1:ℤ) else 0) := by
      cases b <;> cases c <;> simp [a,uv,p]
    rw [map_mul,va,va,map_pow,et,pow_two,← exp_add,← exp_add,exp_inj] at val
    cases i <;> cases l <;> simp at val ⊢ <;> omega
  subst l
  have h := mul_left_cancel₀ (show (if i then π.val else 1) ≠ 0 by split <;> simp [np])
    (show (if i then π.val else 1) * (if j then u.val else 1) =
      (if i then π.val else 1) * ((if r then u.val else 1) * t^2) by rw [← mul_assoc]; exact eq)
  cases j <;> cases r <;> first | rfl | skip
  · simp at h
    have sq : u.val = (t⁻¹)^2 := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h.symm
    exact (ns ((isSquare_iff_exists_sq _).mpr ⟨_,sq⟩)).elim
  simp at h
  exact (ns ((isSquare_iff_exists_sq _).mpr ⟨_,h⟩)).elim

end
end ACSP.Sp.PlaneTest
