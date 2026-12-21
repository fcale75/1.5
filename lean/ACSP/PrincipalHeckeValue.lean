import ACSP.PrincipalTestValue
import ACSP.PrincipalHecke
import ACSP.PrincipalAveraging

/-! # Computing the scalar by a finite sum

At a sufficiently deep principal level J, keep only the cosets
in B J. The weight of u d J is the inducing character at d.
-/
namespace ACSP.Picard.Sim.Pivot
open Principal CosetInduction
open scoped Classical
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k Z : Type} [Field k] [CommRing Z]
    (χ : Torus ℚ_[t] I →* kˣ) (q : ℕ)
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I
local notation "J" => fullLevel t I q
local notation "V" => space (upper ℚ_[t] I) diag χ
local notation "A" => series (upper ℚ_[t] I) diag χ

def triangular (t : ℕ) [Fact t.Prime] (I : Type) : Subgroup (GroupAt ℚ_[t] I) where
  carrier := {g | ∃ u ∈ upper ℚ_[t] I, ∃ d, g = u * diag d}
  one_mem' := ⟨1,(upper _ _).one_mem,1,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,d,rfl⟩ ⟨v,hv,e,rfl⟩
    refine ⟨_,(upper _ _).mul_mem hu (normalizes d v hv),d*e,?_⟩
    rw [map_mul]
    group
  inv_mem' := by
    rintro _ ⟨u,hu,d,rfl⟩
    refine ⟨_,normalizes d⁻¹ _ ((upper _ _).inv_mem hu),d⁻¹,?_⟩
    rw [map_inv]
    group

def cell (g : G) : Prop := ∃ d : Torus F I, ∃ u ∈ upper F I,
    ∃ h ∈ J, g = u * diag d * h

theorem cell_move (g b h : G) (hb : b ∈ triangular t I) (hh : h ∈ J) :
    cell q (b*g*h) ↔ cell q g := by
  have move (y c r : G) (hc : c ∈ triangular t I) (hr : r ∈ J)
      (hy : cell q y) : cell q (c*y*r) := by
    obtain ⟨d,u,hu,z,hz,rfl⟩ := hy
    obtain ⟨v,hv,e,eq⟩ := (triangular t I).mul_mem hc
      (show u * diag d ∈ triangular t I from ⟨u,hu,d,rfl⟩)
    exact ⟨e,v,hv,z*r,(J).mul_mem hz hr,by rw [← eq]; group⟩
  refine ⟨fun h' => ?_,move g b h hb hh⟩
  simpa only [← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right,inv_mul_cancel,one_mul]
    using move _ _ _ ((triangular t I).inv_mem hb) ((J).inv_mem hh) h'

def weight (g : G) : k := if h : cell q g then (χ h.choose).val else 0

theorem weight_eq (f : V) (one : f.val 1 = 1) (fix : ∀ h ∈ J, (A) h f = f) (g : G) :
    weight χ q g = if cell q g then f.val g else 0 := by
  by_cases e : cell q g
  · obtain ⟨u,hu,h,hh,eq⟩ := e.choose_spec
    have h1 := congrFun (congrArg Subtype.val (fix h hh)) 1
    change f.val (1*h) = f.val 1 at h1
    rw [one_mul,one] at h1
    simp only [weight,e,↓reduceDIte,↓reduceIte]
    conv => rhs; rw [eq,f.property.2 u hu,h1,mul_one]
  simp [weight,e]

variable [Fintype I]

theorem weight_mem (f : V) (one : f.val 1 = 1) (fix : ∀ h ∈ J, (A) h f = f) :
    weight χ q ∈ space (upper F I) diag χ ∧
      ∀ h ∈ J, ∀ g, weight χ q (g*h) = weight χ q g := by
  have right (h) (hh : h ∈ J) (g) : weight χ q (g*h) = weight χ q g := by
    have mv := cell_move q g 1 h (triangular t I).one_mem hh
    rw [one_mul] at mv
    have e : f.val (g*h) = f.val g := congrFun (congrArg Subtype.val (fix h hh)) g
    rw [weight_eq χ q f one fix,weight_eq χ q f one fix,mv,e]
  refine ⟨⟨smooth_of_fixed (full_open q) (fun h hh => funext (right h hh)),?_⟩,right⟩
  intro u hu d g
  have mv := cell_move q g (u * diag d) 1 ⟨u,hu,d,rfl⟩ (J).one_mem
  rw [mul_one] at mv
  rw [weight_eq χ q f one fix,weight_eq χ q f one fix,mv,f.property.2 u hu]
  split <;> simp

variable (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)

def hecke_value (z : Z) : k :=
  let c := coefficients (J) C (full_open q) z
  ∑ i ∈ c.support, c i * weight χ q i.out

theorem weight_test (f : V) (one : f.val 1 = 1) (fix : ∀ h ∈ J, (A) h f = f) :
    ∃ w : V, w.val 1 = 1 ∧ ∀ z, (C.act (A) (Principal.smooth _ _ _) z w).val 1 =
      hecke_value χ q C z := by
  obtain ⟨mem,right⟩ := weight_mem χ q f one fix
  let w : V := ⟨_,mem⟩
  have h1 : cell (t := t) (I := I) q 1 := ⟨1,1,(upper _ _).one_mem,1,(J).one_mem,by simp⟩
  refine ⟨w,by change weight _ _ _ = _; rw [weight_eq χ q f one fix,ite_eq_left h1,one],?_⟩
  intro z
  have hw : ∀ a ∈ J, (A) a w = w := fun a ha => Subtype.ext (funext (right a ha))
  rw [finite_formula (J) (full_open q) C (A) (Principal.smooth _ _ _) z hw
    (fun i => i.out) (fun i => QuotientGroup.out_eq' i)]
  let ev := (LinearMap.proj (1:G)).comp (space (upper F I) diag χ).subtype
  change ev _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change _ * weight χ q (1 * i.out) = _
  rw [one_mul]

theorem eventually_scalar [Nontrivial (V)] (tk : (t:k) ≠ 0) (m : ℕ)
    (reg : DistinctOnUnits χ (direction (t := t) ℚ_[t] m)) :
    ∃ n, ∀ q ≥ n, ∀ z, ∀ v : V,
      C.act (A) (Principal.smooth _ _ _) z v = hecke_value χ q C z • v := by
  obtain ⟨f,one⟩ := normalized_test (χ := χ)
  obtain ⟨n,h⟩ := Ball.has_level (A) (Principal.smooth _ _ _) f
  refine ⟨n,fun q le z v => ?_⟩
  obtain ⟨w,hw,e⟩ := weight_test χ q C f one (fun g hg => h g (full_anti le hg))
  rw [central_value tk m reg C w hw,e]

open LocalInertia Filter

/-- It suffices to check nonvanishing of the finite sum at arbitrarily
deep levels. The level may depend on the central operator. -/
def finite_toral (tk : (t:k) ≠ 0) (ev : (weil t →* GroupAt k I) → Z →+* k)
    (test : ∀ (ξ : Torus F I →* kˣ) (m : ℕ), IsLocallyConstant ξ →
      DistinctOnUnits ξ (direction (t := t) F m) →
      Nontrivial (space (upper F I) diag ξ) →
      ∀ z, ev (toralImage (normalized 1 (inverseHalf (Units.mk0 (t:k) tk)) ξ)) z ≠ 0 →
      ∃ᶠ n in atTop, hecke_value ξ n C z ≠ 0) :
    ToralCenter t I k :=
  TestComparison.toral {
    Z := Z
    center := C
    eval := ev
    test := by
      intro ξ m lc reg nt u hu z nz
      have eq : u = Units.mk0 (t:k) tk := Units.ext hu
      subst u
      obtain ⟨f,one⟩ := normalized_test (χ := ξ)
      obtain ⟨b,hb⟩ := eventually_scalar ξ C tk m reg
      obtain ⟨n,live,le⟩ := ((test ξ m lc reg nt z nz).and_eventually (eventually_ge_atTop b)).exists
      refine ⟨f,one,?_⟩
      rw [hb n le z f]
      change hecke_value ξ n C z * f.val 1 ≠ 0
      rwa [one,mul_one]
  } tk

end
end ACSP.Picard.Sim.Pivot
