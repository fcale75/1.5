import ACSP.IdeleUnits

/-!
# Congruences on global units away from the split place

Here Chevalley's theorem is an explicit input about units of the ring
of integers. It is independent of the quaternion group and its levels.
-/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain HeightOneSpectrum Filter Topology
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

def Chevalley (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (p : HeightOneSpectrum (𝓞 F)) (n : ℕ), n ≠ 0 →
    ∃ S : Set (HeightOneSpectrum (𝓞 F)), S.Finite ∧ p ∉ S ∧
      ∃ m : ℕ, ∀ a : (𝓞 F)ˣ, (∀ v ∈ S, a.val - 1 ∈ v.asIdeal ^ m) →
        ∃ b : (𝓞 F)ˣ, a = b^n

def Supported (p : Pl) (z : Adˣ) : Prop := ∀ v, v ≠ p → z.val v = 1

theorem eval_continuous (v : Pl) : Continuous (fun x : Adˣ => x.val v) := by
  let R := fun w : Pl => w.adicCompletion F
  let O := fun w : Pl => (w.adicCompletionIntegers F : Set (R w))
  have h : Continuous (fun x : Ad => x v) :=
    RestrictedProduct.continuous_eval (R := R) (A := O) (𝓕 := cofinite) v
  exact h.comp Units.continuous_val

theorem near_one (v : Pl) (m : ℕ) :
    ∀ᶠ z : Adˣ in 𝓝 1, Valued.v (z.val v - 1) ≤ WithZero.exp (-(m:ℤ)) := by
  obtain ⟨π,hπ,_⟩ := LocalHamilton.uniformizer v
  have nz : π.val ≠ 0 := by
    intro e
    rw [e,map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have eq : Valued.v (π.val ^ m) = WithZero.exp (-(m:ℤ)) := by
    rw [map_pow,hπ,← WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one]
  have lim : Tendsto (fun z : Adˣ => z.val v - 1) (𝓝 1) (𝓝 0) := by
    have h := ((eval_continuous v).sub (continuous_const (y := 1))).tendsto 1
    simpa only [Pi.sub_apply,show (1:Adˣ).val v = 1 from rfl,sub_self] using! h
  filter_upwards [lim.eventually (Metric.closedBall_mem_nhds 0
    (norm_pos_iff.mpr (pow_ne_zero m nz)))] with z hz
  rw [← eq,← Valued.toNormedField.norm_le_iff]
  simpa only [Metric.mem_closedBall,dist_zero_right] using hz

theorem unit_at (v : Pl) (a : (𝓞 F)ˣ) :
    Valued.v (((data F).δ (globalUnit F a)).val v - 1) = v.intValuation (a.val - 1) := by
  rw [← LocalHamilton.valued_integer,
    map_sub (algebraMap (𝓞 F) (v.adicCompletionIntegers F)),map_one (algebraMap (𝓞 F) (v.adicCompletionIntegers F))]
  rfl

theorem Chevalley.away (C : Chevalley F) (p : Pl) (n : ℕ) (ne : n ≠ 0) :
    ∃ W ∈ 𝓝 (1 : Adˣ), ∀ a : (𝓞 F)ˣ, ∀ x ∈ W, ∀ y, Supported p y →
      (data F).δ (globalUnit F a) = x*y → ∃ b : (𝓞 F)ˣ, a = b^n := by
  obtain ⟨S,fin,out,m,test⟩ := C p n ne
  let W := {x : Adˣ | ∀ v ∈ S, Valued.v (x.val v - 1) ≤ WithZero.exp (-(m:ℤ))}
  have near : W ∈ 𝓝 (1 : Adˣ) := (eventually_all_finite fin).mpr fun v _ => near_one v m
  refine ⟨W,near,fun a x hx y hy eq => test a ?_⟩
  intro v hv
  rw [← intValuation_le_pow_iff_mem,← unit_at,eq]
  change Valued.v (x.val v * y.val v - 1) ≤ _
  rw [hy v (by rintro rfl; exact out hv),mul_one]
  exact hx v hv

end
end ACSP.FiniteIdeles
