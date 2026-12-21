import ACSP.FourierJacquet

/-! # Integral specialization of the Jacquet formula

The coefficient field in characteristic zero and the residue field
are related only by an integral ring mapping to both. The finite sums
are compared over that ring before reducing. -/
namespace ACSP.Picard.CosetInduction
noncomputable section
variable {K k R X Y : Type} [Field K] [Field k] [CommRing R]
    (ι : R →+* K) (inj : Function.Injective ι) (red : R →+* k)

include inj in
theorem orbit_sum_reduction (p : X → Y) (b : X →₀ R) (a : Fin 3 → Y)
    (eq : Finsupp.mapDomain p (b.mapRange ι (map_zero ι)) =
      ∑ j, Finsupp.single (a j) (1:K)) :
    Finsupp.mapDomain p (b.mapRange red (map_zero red)) =
      ∑ j, Finsupp.single (a j) (1:k) := by
  have integral : Finsupp.mapDomain p b = ∑ j, Finsupp.single (a j) (1:R) := by
    rw [Finsupp.mapDomain_mapRange p b ι _ (map_add ι)] at eq
    have h : (Finsupp.mapDomain p b).mapRange ι (map_zero ι) =
        (∑ j, Finsupp.single (a j) (1:R)).mapRange ι (map_zero ι) := by
      rw [eq,Finsupp.mapRange_finsetSum]
      simp only [Finsupp.mapRange_single,map_one]
    exact Finsupp.ext fun y => inj (congrArg (fun v : Y →₀ K => v y) h)
  rw [Finsupp.mapDomain_mapRange p b red _ (map_add red),integral,Finsupp.mapRange_finsetSum]
  simp only [Finsupp.mapRange_single,map_one]

variable {G T : Type} [Group G] [CommGroup T] [TopologicalSpace G] [IsTopologicalGroup G]
    (U J : Subgroup G) (τ : T →* G) {Z : Type} [CommRing Z]
    (C : SmoothCenter G K Z) (op : IsOpen (J : Set G))

theorem central_value_at_one (z : Z) (χ : T →* Kˣ) (v : Principal.space U τ χ)
    (fix : ∀ h ∈ J, Principal.series U τ χ h v = v) :
    valueOnCosets U J τ v (coefficients J C op z) =
    (C.act (Principal.series U τ χ) (Principal.smooth _ _ _) z v).val 1 := by
  rw [fixed_action J op C _ _ z fix]
  generalize coefficients J C op z = b
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]; rfl
  | single i c =>
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective i
    rw [value_point U J τ v fix,evaluate_point]
    change c * v.val g = c * v.val (1*g)
    rw [one_mul]

end
end ACSP.Picard.CosetInduction

namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I K k R Z Z₀ : Type} [Fintype I] [Field K] [Field k]
    [CommRing R] [CommRing Z] [CommRing Z₀]
    (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)
    (D : SmoothCenter (GroupAt ℚ_[t] I) K Z₀)
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I
local notation "U" => upper ℚ_[t] I
local notation "J" => fullLevel t I

def LiftedCoefficients (ι : R →+* K) (red : R →+* k) (z : Z) (u : Z₀) : Prop :=
  ∃ᶠ n in atTop, ∃ b : ((G) ⧸ J n) →₀ R,
    b.mapRange ι (map_zero ι) = coefficients (J n) D (full_open n) u ∧
    b.mapRange red (map_zero red) = coefficients (J n) C (full_open n) z

variable [IsAlgClosed K] [CharZero K]

theorem jacquet_of_lift (ι : R →+* K) (inj : Function.Injective ι) (red : R →+* k)
    (z : Z) (u : Z₀) (a : Fin 3 → T) (lift : LiftedCoefficients C D ι red z u)
    (induction_law : ∀ χ : (T) →* Kˣ, IsLocallyConstant χ → ∀ v : Principal.space (U) diag χ,
      D.act (Principal.series (U) diag χ) (Principal.smooth _ _ _) u v =
        (∑ j, (χ (a j)).val) • v) :
    JacquetTest C z (fun j => diag (a j)) := by
  rw [jacquet_test_iff]
  apply lift.mono
  rintro n ⟨b,hb,hk⟩
  rw [← hk]
  apply orbit_sum_reduction ι inj red _ b
  rw [hb]
  apply jacquet_formula (U) (J n) diag diag_cont normalizes (full_open n) _ a
  intro χ lc v fix
  rw [central_value_at_one (U) (J n) diag D (full_open n) u χ v fix,induction_law χ lc]
  rfl

end
end ACSP.Picard.Sim.Ball
