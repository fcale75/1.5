import ACSP.SplitRayBound

/-! # Fixed level at the other ramified primes

A norm group in a cyclic extension of p-power degree contains all
p^n-th powers for some n. Away from p this kills the principal units.
-/
namespace ACSP.TwoLines.SplitPlaces
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
open Hermitian LocalGroups
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "Ad" => 𝔸ᶠ[E]ˣ
local notation "U" => ℤ_[p]ˣ
variable (P : SplitPlaces E p) (V : OpenSubgroup (𝔸ᶠ[E]ˣ))
local notation "ψ" => P.φ.comp P.σ.toRingHom

open IsLocalRing Filter Topology
local notation "O" r:max => HeightOneSpectrum.adicCompletionIntegers E r
local notation "K" r:max => HeightOneSpectrum.adicCompletion E r

def deep (r : Pl) (p : ℕ) : Subgroup (K r)ˣ :=
  ⨅ n : ℕ, (powMonoidHom (p^n) : (K r)ˣ →* (K r)ˣ).range

theorem in_deep (r : Pl) (good : (p : 𝓞 E) ∉ r.asIdeal)
    (x : (K r)ˣ) (u : x ∈ localUnits r) (near : ‖x.val-1‖ < 1) : x ∈ deep r p := by
  have := LocalHamilton.henselian r
  have nz : (p : ResidueField (O r)) ≠ 0 := by
    have h := mt (LocalHamilton.reduce_zero r (p : 𝓞 E)).mp good
    rwa [map_natCast] at h
  let a : (O r)ˣ :=
    ⟨⟨x.val,u.1⟩,⟨x.inv,u.2⟩,Subtype.ext x.val_inv,Subtype.ext x.inv_val⟩
  have mem : a ∈ (Exceptional.modPrime (O r)).ker := by
    rw [Exceptional.principal,← sub_eq_zero,← map_one (residue (O r)),← map_sub,
      LocalHamilton.small]
    exact Valued.toNormedField.norm_lt_one_iff.mp near
  let y : (Exceptional.modPrime (O r)).ker := ⟨a,mem⟩
  have roots (n : ℕ) : ∃ z : (Exceptional.modPrime (O r)).ker, z^(p^n) = y := by
    induction n with
    | zero => exact ⟨y,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨c,hc⟩ := Exceptional.principal_power nz b
      exact ⟨c,by rw [pow_succ',pow_mul,hc,hb]⟩
  apply Subgroup.mem_iInf.mpr
  intro n
  obtain ⟨z,hz⟩ := roots n
  let f := (LocalProduct.includeUnits r).comp (Exceptional.modPrime (O r)).ker.subtype
  exact ⟨f z,(map_pow f z (p^n)).symm.trans (congrArg f hz)⟩

def tameUnits : Subgroup Ad :=
  (integral E).units ⊓ ⨅ r : ↥P.S, (deep r.val p).comap (component r.val)

theorem tame_open : IsOpen (P.tameUnits : Set Ad) := by
  apply P.tameUnits.isOpen_of_mem_nhds (g := 1)
  let T (r : ↥P.S) := {x : Ad | ‖(component r.val x).val - 1‖ < 1}
  have op (r : ↥P.S) : IsOpen (T r) :=
    isOpen_lt ((eval_continuous r.val).sub continuous_const).norm continuous_const
  have one : (1 : Ad) ∈ ⋂ r, T r := Set.mem_iInter.mpr fun r => by simp [T]
  filter_upwards [(open_units E).mem_nhds (integral E).units.one_mem,
    (isOpen_iInter_of_finite op).mem_nhds one] with x unit all
  refine ⟨unit,Subgroup.mem_iInf.mpr fun r => ?_⟩
  exact in_deep _ (P.different r r.property) _ ⟨unit.1 r.val,unit.2 r.val⟩
    (Set.mem_iInter.mp all r)

def tameLevel : OpenSubgroup Ad := ⟨P.tameUnits,P.tame_open⟩

/-- Necessary local containments for a norm subgroup. At unramified
places all units are norms, at split places all elements are norms. -/
structure NormConditions (H : Subgroup (𝔸ᶠ[E]ˣ)) : Prop where
  opened : IsOpen (H : Set Ad)
  principal : (data E).δ.range ≤ H
  powers : ∃ n : ℕ, ∀ x : Ad, x^(p^n) ∈ H
  local_units : ∀ y : Ad, component P.t y = 1 → component P.t' y = 1 →
    (∀ r ∈ P.S, component r y = 1) →
    (∀ r : Pl, r ≠ P.v → r ≠ P.v' → val r y = 1) → y ∈ H

theorem norm_to_ray {H : Subgroup Ad} (h : P.NormConditions H) :
    P.RayConditions P.tameLevel H := by
  classical
  obtain ⟨n,power⟩ := h.powers
  refine ⟨h.opened,h.principal,?_⟩
  intro x hx y ht ht' eq
  have get (r : Pl) (hr : r ∈ P.S) : ∃ z : (K r)ˣ, z^(p^n) = component r y := by
    rw [eq r (fun e => P.first (by subst r; exact hr)) (fun e => P.second (by subst r; exact hr))
      (fun e => P.not_exceptional P.φ (by subst r; exact hr)) (fun e => P.not_exceptional ψ (by subst r; exact hr))]
    have a : component r x ∈ deep r p := Subgroup.mem_iInf.mp hx.2 ⟨r,hr⟩
    exact Subgroup.mem_iInf.mp a n
  let z := fun r : Pl => if hr : r ∈ P.S then (get r hr).choose else 1
  let b := prescribe P.S z
  have atS (r : Pl) (hr : r ∈ P.S) : component r (y / b^(p^n)) = 1 := by
    rw [map_div,map_pow,show component r b = z r from prescribe_inside _ _ _ hr,
      show z r = (get r hr).choose by simp [z,hr],(get r hr).choose_spec,div_self']
  have out (r : Pl) (hr : r ∉ P.S) : component r (y / b^(p^n)) = component r y := by
    have e : component r b = 1 := by
      rw [show b = ∏ q ∈ P.S, atOnePlace q (z q) from rfl,map_prod]
      exact Finset.prod_eq_one fun q hq => atOnePlace_away _ _ _ (fun t => hr (t.symm ▸ hq))
    rw [map_div,map_pow,e,one_pow,div_one]
  have a := (out P.t (P.not_exceptional _)).trans ht
  have c := (out P.t' (P.not_exceptional _)).trans ht'
  have hy : y / b^(p^n) ∈ H := by
    apply h.local_units _ a c atS
    intro r hr hr'
    have e : component r (y / b^(p^n)) = 1 ∨ component r (y / b^(p^n)) = component r x := by
      by_cases s : r ∈ P.S
      · exact Or.inl (atS _ s)
      by_cases t : r = P.t
      · exact Or.inl (t.symm ▸ a)
      by_cases t' : r = P.t'
      · exact Or.inl (t'.symm ▸ c)
      exact Or.inr ((out r s).trans (eq r hr hr' t t'))
    apply WithZero.coe_injective
    rw [coe_val,← component_val]
    rcases e with e|e
    · rw [e,Units.val_one,map_one,WithZero.coe_one]
    rw [e,component_val,← coe_val,(units_iff x).mp hx.1]
  simpa only [div_mul_cancel] using H.mul_mem hy (power b)

theorem norm_bound (odd : p ≠ 2) (inv : Function.Involutive P.σ) :
    ∃ d : ℕ, ∀ H : Subgroup Ad, P.NormConditions H → H.index ≤ d := by
  obtain ⟨d,bd⟩ := P.ray_bound P.tameLevel odd inv
  exact ⟨d,fun _ h => bd _ (P.norm_to_ray h)⟩

end
end ACSP.TwoLines.SplitPlaces
