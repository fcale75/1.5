import ACSP.IdealZetaSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The Euler product by removing finite sets of prime ideals -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

def sift (S : Finset Pl) (f : Idl → ℂ) (I : Idl) : ℂ :=
  if ∀ v ∈ S, ¬v.asIdeal ∣ I then f I else 0

omit [NumberField K] in
theorem sift_bound (S : Finset Pl) (f : Idl → ℂ) (I : Idl) :
    ‖sift S f I‖ ≤ ‖f I‖ := by
  unfold sift
  split <;> simp

variable {f : Ideal (𝓞 K) → ℂ}

theorem sift_step (hf : Summable f) (mul : ∀ I J, f (I*J) = f I * f J)
    (S : Finset Pl) (v : Pl) (hv : v ∉ S) :
    (∑' I, sift (insert v S) f I) = (1 - f v.asIdeal) * ∑' I, sift S f I := by
  let A := {I : Idl | v.asIdeal ∣ I}
  let g := A.indicator (sift S f)
  have cut (I : Idl) : sift (insert v S) f I = sift S f I - g I := by
    by_cases h : v.asIdeal ∣ I
    · rw [show g I = sift S f I from Set.indicator_of_mem (show I ∈ A from h) _,sub_self]
      exact ite_eq_right fun k => k v (Finset.mem_insert_self _ _) h
    · rw [show g I = 0 from Set.indicator_of_notMem (show I ∉ A from h) _,sub_zero]
      simp [sift,h]
  have inj : Function.Injective (fun I : Idl => v.asIdeal * I) :=
    mul_right_injective₀ (show v.asIdeal ≠ 0 from v.ne_bot)
  have support : Function.support g ⊆ Set.range (fun I : Idl => v.asIdeal * I) := by
    intro I hI
    by_cases h : v.asIdeal ∣ I
    · obtain ⟨J,e⟩ := h
      exact ⟨J,e.symm⟩
    exact (hI (Set.indicator_of_notMem (show I ∉ A from h) _)).elim
  have factor (I : Idl) : g (v.asIdeal*I) = f v.asIdeal * sift S f I := by
    have test : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal*I) ↔ ∀ w ∈ S, ¬ w.asIdeal ∣ I := by
      refine ⟨fun h w hw d => h w hw (dvd_mul_of_dvd_right d _),?_⟩
      intro h w hw d
      rcases (Ideal.prime_of_isPrime w.ne_bot w.isPrime).dvd_or_dvd d with a|a
      · have eq := HeightOneSpectrum.asIdeal_injective
          (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp a))
        exact hv (eq.symm ▸ hw)
      exact h w hw a
    rw [show g (v.asIdeal*I) = sift S f (v.asIdeal*I) from
      Set.indicator_of_mem (show v.asIdeal*I ∈ A from dvd_mul_right v.asIdeal I) _]
    unfold sift
    rw [if_congr test (mul _ _) rfl]
    split <;> simp
  have su : Summable (sift S f) := hf.norm.of_norm_bounded (sift_bound S f)
  simp_rw [cut]
  rw [su.tsum_sub (show Summable g from su.indicator A),← inj.tsum_eq support]
  simp_rw [factor]
  rw [tsum_mul_left,sub_mul,one_mul]

theorem sift_product (hf : Summable f) (mul : ∀ I J, f (I*J) = f I * f J)
    (S : Finset Pl) :
    (∑' I, sift S f I) = (∏ v ∈ S, (1 - f v.asIdeal)) * ∑' I, f I := by
  induction S using Finset.induction_on with
  | empty => simp [sift]
  | @insert v S h ih => rw [sift_step hf mul S v h,ih,Finset.prod_insert h,mul_assoc]

/-- Remove each prime ideal in turn. In the limit only the unit ideal remains. -/
theorem euler (hf : Summable f) (mul : ∀ I J, f (I*J) = f I * f J)
    (one : f ⊤ = 1) (zero : f ⊥ = 0) :
    Tendsto (fun S : Finset Pl => (∏ v ∈ S, (1 - f v.asIdeal)) * ∑' I, f I)
      atTop (𝓝 1) := by
  let g : Idl → ℂ := fun I => if I = ⊤ then 1 else 0
  have lim (I : Idl) : Tendsto (fun S : Finset Pl => sift S f I) atTop (𝓝 (g I)) := by
    apply tendsto_const_nhds.congr'
    by_cases top : I = ⊤
    · subst I
      have h (v : Pl) : ¬ v.asIdeal ∣ ⊤ := fun e => v.isPrime.ne_top
        (top_unique (Ideal.dvd_iff_le.mp e))
      exact Eventually.of_forall fun _ => by simp [sift,g,one,h]
    by_cases bot : I = ⊥
    · exact Eventually.of_forall fun S => by simp [sift,g,bot,zero]
    obtain ⟨P,mx,le⟩ := Ideal.exists_le_maximal I top
    let v : Pl := ⟨P,mx.isPrime,fun e => bot (eq_bot_iff.mpr (e ▸ le))⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset Pl)] with S hs
    have h : v ∈ S := hs (Finset.mem_singleton_self _)
    exact (ite_eq_right top).trans (ite_eq_right (fun x => x v h (Ideal.dvd_iff_le.mpr le))).symm
  have h := tendsto_tsum_of_dominated_convergence (f := fun S => sift S f) hf.norm lim
    (Eventually.of_forall (fun S => sift_bound S f))
  have total : ∑' I, g I = 1 := by
    rw [tsum_eq_single ⊤ (fun I h => ite_eq_right h)]
    simp
  simpa only [sift_product hf mul,total] using h

end
end ACSP.PrimeSeries
