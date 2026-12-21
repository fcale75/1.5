import ACSP.SUnitNormIndex
import ACSP.CyclicRayIndex

/-! # From the index of norms of S-units to the cyclic index inequality -/
namespace ACSP.FiniteIdeles.LocalIndex
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses TwoLines
open scoped NumberField.AdeleRing Classical
variable {E : Type} [Field E] [NumberField E]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "Ad" => 𝔸ᶠ[E]ˣ
variable (S : Finset (HeightOneSpectrum (𝓞 E)))
    (N : ∀ v : ↥S, Subgroup (v.val.adicCompletion E)ˣ)

theorem in_kernel (x : restricted S) :
    x ∈ (project S N).ker ↔ ∀ v : ↥S, component v.val x.val ∈ N v := by
  rw [MonoidHom.mem_ker,funext_iff]
  exact forall_congr' fun v => QuotientGroup.eq_one_iff _

theorem in_level {x : Ad} (hx : x ∈ restricted S)
    (loc : ∀ v : ↥S, component v.val x ∈ N v) : x ∈ level S N :=
  (le_sup_right : _ ≤ level S N) ⟨⟨x,hx⟩,(in_kernel S N _).mpr loc,rfl⟩

theorem level_open (op : ∀ v, IsOpen (N v : Set (v.val.adicCompletion E)ˣ)) :
    IsOpen (level S N : Set Ad) := by
  let T : Set Ad := ⋂ v : ↥S, (component v.val) ⁻¹' (N v : Set _)
  have ot : IsOpen T := isOpen_iInter_of_finite fun v => (op v).preimage
    (Units.isEmbedding_val₀.isInducing.continuous_iff.mpr (eval_continuous v.val))
  have one : (1 : Ad) ∈ T := Set.mem_iInter.mpr fun v => by
    change component v.val 1 ∈ N v
    rw [map_one]
    exact (N v).one_mem
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  apply Filter.mem_of_superset (((open_units E).inter ot).mem_nhds
    (show (1 : Ad) ∈ _ from ⟨(integral E).units.one_mem,one⟩))
  exact fun x hx => in_level S N (fun v _ => (units_iff x).mp hx.1 v)
    (fun v => Set.mem_iInter.mp hx.2 v)

theorem level_power (pr : PrincipalAway (S : Set Pl)) {d : ℕ}
    (power : ∀ v : ↥S, ∀ a : (v.val.adicCompletion E)ˣ, a^d ∈ N v)
    (x : Ad) : x^d ∈ level S N := by
  obtain ⟨a,ha⟩ := decompose S pr x
  have mem : (x / (data E).δ a)^d ∈ level S N :=
    in_level S N ((restricted S).pow_mem ha d) fun v => by rw [map_pow]; exact power v _
  have diag : (data E).δ a ∈ level S N := (le_sup_left : _ ≤ level S N) ⟨a,rfl⟩
  have h := (level S N).mul_mem ((level S N).pow_mem diag d) mem
  rwa [← mul_pow,mul_div_cancel] at h

/-- It suffices that global norms among S-units are local norms and
that their index is at most the product of local indices divided by d.
Equality between global and everywhere local norms is unnecessary. -/
theorem lower (pr : PrincipalAway (S : Set Pl)) {d : ℕ}
    (U : Subgroup (sUnits (S : Set Pl))) [U.FiniteIndex]
    (compat : ∀ a ∈ U, ∀ v : ↥S, component v.val ((data E).δ a.val) ∈ N v)
    (bound : U.index * d ≤ ∏ v : ↥S, (N v).index) :
    d ≤ (level S N).index := by
  have sub : U ≤ (project S N).ker.comap (diagonal S) :=
    fun a ha => (in_kernel S N _).mpr (compat a ha)
  rw [← product_formula S N pr] at bound
  exact Nat.le_of_mul_le_mul_left
    (bound.trans (Nat.mul_le_mul_right _ (Subgroup.index_antitone sub)))
    (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)

variable {p : ℕ} [Fact p.Prime] (P : SplitPlaces E p)

theorem outside (hv : P.v ∈ S) (hv' : P.v' ∈ S)
    (split : ∀ v : ↥S, v.val = P.v ∨ v.val = P.v' → N v = ⊤)
    (unram : ∀ v : ↥S, v.val ≠ P.t → v.val ≠ P.t' → v.val ∉ P.S → localUnits v.val ≤ N v) :
    P.outsideUnits ≤ level S N := by
  rintro x ⟨a,b,c,h⟩
  refine in_level S N (fun v out => h v (by rintro rfl; contradiction)
    (by rintro rfl; contradiction)) ?_
  intro v
  by_cases sp : v.val = P.v ∨ v.val = P.v'
  · rw [split v sp]
    exact Subgroup.mem_top _
  by_cases ram : v.val = P.t ∨ v.val = P.t' ∨ v.val ∈ P.S
  · have one : component v.val x = 1 := by
      rcases ram with e|e|e
      · rw [e,a]
      · rw [e,b]
      exact c _ e
    rw [one]
    exact (N v).one_mem
  push Not at ram sp
  apply unram v ram.1 ram.2.1 ram.2.2
  have unit := h v.val sp.1 sp.2
  have good (y : Ad) (hy : val v.val y = 1) :
      (component v.val y).val ∈ v.val.adicCompletionIntegers E := by
    change Valued.v (y.val v.val) ≤ 1
    rw [← coe_val,hy,WithZero.coe_one]
  exact ⟨good x unit,show ((component v.val x)⁻¹).val ∈ v.val.adicCompletionIntegers E from
    by rw [← map_inv]; exact good _ (by rw [map_inv,unit,inv_one])⟩

theorem ray_lower (odd : p ≠ 2) (inv : Function.Involutive P.σ) (n : ℕ)
    (pr : PrincipalAway (S : Set Pl)) (hv : P.v ∈ S) (hv' : P.v' ∈ S)
    (op : ∀ v, IsOpen (N v : Set (v.val.adicCompletion E)ˣ))
    (split : ∀ v : ↥S, v.val = P.v ∨ v.val = P.v' → N v = ⊤)
    (unram : ∀ v : ↥S, v.val ≠ P.t → v.val ≠ P.t' → v.val ∉ P.S → localUnits v.val ≤ N v)
    (power : ∀ v : ↥S, ∀ a : (v.val.adicCompletion E)ˣ, a^(p^n) ∈ N v)
    (U : Subgroup (sUnits (S : Set Pl))) [U.FiniteIndex]
    (compat : ∀ a ∈ U, ∀ v : ↥S, component v.val ((data E).δ a.val) ∈ N v)
    (bound : U.index * p^n ≤ ∏ v : ↥S, (N v).index) :
    p^n ≤ (P.ray (p^n)).index :=
  P.lower_of_norm odd inv n (level_open S N op) (lower S N pr U compat bound)
    le_sup_left (level_power S N pr power) (outside S N P hv hv' split unram)

end
end ACSP.FiniteIdeles.LocalIndex
