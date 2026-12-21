import ACSP.QuadraticNormCharacter
import ACSP.PositiveApproximation

/-! # Simultaneous approximation in finite square classes with total positivity -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F] {d : F}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "E" => QuadraticAlgebra F d 0
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιv" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))} {q : HeightOneSpectrum (𝓞 F)}

open Topology Hermitian Arithmetic.FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero

theorem dense_positive (fin : S.Finite) :
    DenseRange (fun a : positiveElements F => fun i : S => (ιv i.val) a.val.val) := by
  classical
  by_cases empty : IsEmpty S
  · exact fun y => subset_closure ⟨1,funext fun i => isEmptyElim i⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp empty
  let _ := fin.fintype
  let P := fun i : S => K i.val
  let M := ∏ i : S, below i.val
  have pos : 0 < M := Finset.prod_pos fun i _ => (below_prime i.val).pos
  have small (i : S) : ‖(M : P i)‖ < 1 := by
    have dv : below i.val ∣ M := Finset.dvd_prod_of_mem (fun i : S => below i.val)
      (Finset.mem_univ i)
    have mem : (M : 𝓞 F) ∈ i.val.asIdeal :=
      i.val.asIdeal.mem_of_dvd (Nat.cast_dvd_cast dv) (below_mem i.val)
    have h := (FinitePlace.norm_lt_one_iff_mem F i.val _).mpr mem
    change ‖(ιv i.val) (algebraMap (𝓞 F) F (M : 𝓞 F))‖ < 1 at h
    rwa [map_natCast,map_natCast] at h
  have dense : DenseRange (fun a : F => fun i : S => algebraMap F (P i) a) :=
    dense_completions (v := fun i : S => (FinitePlace.mk i.val).val)
      (fun i => PrimeTopology.nontrivial i.val)
      (fun _ _ ne e => ne (Subtype.ext (PrimeTopology.distinct _ e)))
      (fun i => PrimeTopology.norm i.val) (fun i => i.val.denseRange_algebraMap F)
  intro y
  apply mem_closure_iff.mpr
  intro U op hy
  obtain ⟨a,ha⟩ := dense.exists_mem_open op ⟨y,hy⟩
  let b := fun n : ℕ => a + (1+a^2)*(M:F)^n
  have lim : Tendsto (fun n => fun i : S => (ιv i.val) (b n)) atTop
      (𝓝 (fun i : S => (ιv i.val) a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small i)
    simpa only [b,map_add,map_mul,map_pow,map_natCast,map_one,mul_zero,add_zero] using
      (t.const_mul (1+((ιv i.val) a)^2)).const_add ((ιv i.val) a)
  have nz : ∀ᶠ n in atTop, b n ≠ 0 := by
    by_cases z : a = 0
    · exact Eventually.of_forall fun n => by simp [b,z,pos.ne']
    have h := tendsto_pi_nhds.mp lim i₀
    filter_upwards [h.eventually (eventually_ne_nhds ((map_ne_zero _).mpr z))] with n hn
    exact fun h0 => hn (by rw [h0,map_zero])
  obtain ⟨n,hn,nb⟩ := ((lim.eventually (op.eventually_mem ha)).and nz).exists
  have pb : Units.mk0 (b n) nb ∈ positiveElements F := by
    intro τ
    change 0 < τ (b n)
    simp only [b,map_add,map_mul,map_pow,map_one,map_natCast]
    have ge : 1 ≤ (M : ℝ)^n := one_le_pow₀ (by exact_mod_cast pos)
    nlinarith [sq_nonneg (τ a + 1/2),mul_nonneg (sq_nonneg (τ a)) (sub_nonneg.mpr ge)]
  exact ⟨_,hn,⟨⟨_,pb⟩,rfl⟩⟩

theorem positive_squares (fin : S.Finite) (x : Ad) :
    ∃ a ∈ positiveElements F, ∀ v ∈ S, IsSquare (component v (x / (data F).δ a)) := by
  have := fin.to_subtype
  let y := fun i : S => (component i.val x).val
  have near : ∀ᶠ z in 𝓝 y, ∀ i : S, ∃ u : K i.val, u ≠ 0 ∧ z i = y i * u^2 :=
    eventually_all.mpr fun i => by
      have ct : Tendsto (fun z : ∀ i : S, K i.val => z i) (𝓝 y) (𝓝 (y i)) :=
        (continuous_apply i).tendsto y
      exact ct.eventually (LocalPower.square_near (x := y i) (component i.val x).ne_zero)
  obtain ⟨U,hU,op,hy⟩ := mem_nhds_iff.mp near
  obtain ⟨a,ha⟩ := (dense_positive fin).exists_mem_open op ⟨_,hy⟩
  refine ⟨a.val,a.property,fun v hv => ?_⟩
  obtain ⟨u,nu,eq⟩ := hU ha ⟨v,hv⟩
  let z := Units.mk0 u nu
  have e : component v ((data F).δ a.val) = component v x * z^2 :=
    Units.ext (by rw [Units.val_mul,Units.val_pow_eq_pow_val]; exact eq)
  rw [map_div,e,mul_comm,div_mul_cancel_right,← inv_pow]
  exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩

end
end ACSP.QuadraticForms
