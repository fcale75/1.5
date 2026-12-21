import ACSP.UniformLine
import ACSP.ShearAveraging

/-!
# A nonsingular character at the second split place

For any fixed scale s, the compact family of limiting shears can
be projected simultaneously. After conjugation the same vector
gives a character on every sufficiently deep principal group.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology Shear Frequency
open scoped Matrix
noncomputable section

variable {P k V : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Field k] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (sm : ∀ x, IsLocallyConstant (fun g => ρ g x))
    {K : Set (Binary P)} {a b c : P}

include sm in
theorem project_binary [T2Space P] (lc : IsLocallyConstant ψ)
    (t : ℕ) (tk : (t : k) ≠ 0) (lt : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    {x : V} (occ : freq add ρ (D c b a) x) (cp : IsCompact K) (s : P) :
    ∃ y : V, y ≠ 0 ∧ ∀ X ∈ K, ρ (limitShear s X) y =
      (ψ (s * trace (dual a b * X)) : k) • y := by
  let μ := ρ.comp (N (Fin 3) P).subtype
  obtain ⟨H,inc,fin⟩ := enclose add (MulEquiv.refl (N (Fin 3) P)) μ lc (D c b a)
    t tk lt (fun x => (sm x).comp_continuous continuous_subtype_val)
    (binaryBlock s '' K) (cp.image (continuous_binary s))
  obtain ⟨y,ny,hy,_⟩ := Frequency.project μ (traceChar add (D c b a)) H.subtype occ (fin x)
  refine ⟨y,ny,fun X hx => ?_⟩
  have mem : Sp.n (binaryBlock s X) (binary_sym s X) ∈ H := by
    rw [← shear_eq add]
    exact inc _ ⟨X,hx,rfl⟩
  rw [← binary_trace a b c s X]
  exact hy ⟨_,mem⟩

def HasTrace (ι : SL P →* GroupSp (Fin 3) P) (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V)
    (ψ : P → kˣ) (K : Set (Binary P)) (q s : P) (A : Binary P) (z : V) : Prop :=
  ∀ X ∈ K, ∀ g : SL P, g.val = 1 + q • X →
    ρ (ι g) z = (ψ (s * trace (A * X)) : k) • z

variable {ι : SL P →* GroupSp (Fin 3) P} (axis : ActsOnPair 2 ι)
include sm axis

theorem deep_trace {s : P} (ns : s ≠ 0) {r : ℕ → Pˣ}
    (lim : Tendsto (fun n => (r n).val) atTop (𝓝 0)) (cp : IsCompact K)
    {y : V} (ny : y ≠ 0) (eigen : ∀ X ∈ K,
      ρ (limitShear s X) y = (ψ (s * trace (dual a b * X)) : k) • y) :
    ∀ᶠ n in atTop, ∃ z : V, z ≠ 0 ∧ HasTrace ι ρ ψ K (s * (r n).val^2) s (dual a b) z := by
  let U := {u | ρ u y = y}
  have near : U ∈ 𝓝 1 := by
    have h := (IsLocallyConstant.iff_eventually_eq _).mp (sm y) 1
    simp only [map_one] at h
    exact h
  filter_upwards [uniform_move axis ns lim cp near] with n hn
  let u := movePair (r n)
  refine ⟨ρ u⁻¹ y, (map_ne_zero_iff _ (ρ u⁻¹).injective).mpr ny,?_⟩
  intro X hx g hg
  let l := limitShear s X
  have eq : ρ (l⁻¹ * (u * ι g * u⁻¹)) y = y := hn X hx g hg
  have act : ρ (u * ι g * u⁻¹) y = ρ l y := by
    conv_rhs => rw [← eq]
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left]
  apply (ρ u).injective
  rw [map_smul,← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
    ← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,act]
  exact eigen X hx

theorem high_rank_trace [NeZero (2:P)] [T2Space P] (lc : IsLocallyConstant ψ)
    (t : ℕ) (tk : (t : k) ≠ 0) (lt : Tendsto (fun m : ℕ => (t : P)^m) atTop (𝓝 0))
    {M : Mat P} (sym : M.IsSymm) (high : 1 < M.rank) {x : V} (occ : freq add ρ M x) :
    ∃ a b : P, a ≠ 0 ∧ b ≠ 0 ∧ ∀ s : P, s ≠ 0 → ∀ r : ℕ → Pˣ,
      Tendsto (fun n => (r n).val) atTop (𝓝 0) → ∀ K : Set (Binary P), IsCompact K →
      ∀ᶠ n in atTop, ∃ z : V, z ≠ 0 ∧ HasTrace ι ρ ψ K (s * (r n).val^2) s (dual a b) z := by
  obtain ⟨A,a,b,c,ha,hb,e⟩ := diagonalize_last M sym high
  have h := Sp.transport add ρ occ A
  rw [e] at h
  refine ⟨a,b,ha,hb,fun s ns r lim K cp => ?_⟩
  obtain ⟨_,ny,hy⟩ := project_binary add ρ sm lc t tk lt h cp s
  exact deep_trace ρ sm axis ns lim cp ny hy

end
end ACSP.Sp.Line
