import ACSP.Frequency
import ACSP.Periodic
import Mathlib.Order.Zorn

/-!
# Twisted coinvariants detect every nonzero vector

Take a maximal invariant subspace avoiding x. In the quotient, every
nonzero invariant subspace contains the image of x. Each shear acts by
a scalar there, by the periodic operator lemma. These scalars form a
character, and the quotient factors through its twisted coinvariants.
No countability, admissibility or uniform bound on the periods is used.
-/
namespace ACSP.Frequency
open Module

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]

def Essential (T : G → End k V) (x : V) : Prop :=
  ∀ U : Submodule k V, (∀ g y, y ∈ U → T g y ∈ U) → ∀ y ∈ U, y ≠ 0 → x ∈ U

variable (ρ : G →* V ≃ₗ[k] V)

theorem quotient_avoiding (x : V) (U₀ : Submodule k V) (miss : x ∉ U₀)
    (stable₀ : ∀ g v, v ∈ U₀ → ρ g v ∈ U₀) :
    ∃ (W : Submodule k V) (T : G → End k (V ⧸ W)),
      U₀ ≤ W ∧ W.mkQ x ≠ 0 ∧ (∀ g y, T g (W.mkQ y) = W.mkQ (ρ g y)) ∧ Essential T (W.mkQ x) := by
  let S := {W : Submodule k V | x ∉ W ∧ ∀ g y, y ∈ W → ρ g y ∈ W}
  have start : U₀ ∈ S := ⟨miss,stable₀⟩
  have upper (c : Set (Submodule k V)) (sub : c ⊆ S)
      (chain : IsChain (· ≤ ·) c) (U : Submodule k V) (hu : U ∈ c) :
      ∃ W ∈ S, ∀ Z ∈ c, Z ≤ W := by
    have mem := fun y : V => Submodule.mem_sSup_of_directed (z := y)
      (show c.Nonempty from ⟨U,hu⟩) chain.directedOn
    refine ⟨sSup c,⟨?_,?_⟩,fun Z hZ => le_sSup hZ⟩
    · intro h
      obtain ⟨Z,hZ,hx⟩ := (mem x).mp h
      exact (sub hZ).1 hx
    · intro g y hy
      obtain ⟨Z,hZ,hy'⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨Z,hZ,(sub hZ).2 _ _ hy'⟩
  obtain ⟨W,incl,max⟩ := zorn_le_nonempty₀ S upper U₀ start
  have good := max.prop
  let T := fun g => W.mapQ W (ρ g).toLinearMap (fun y h => good.2 g y h)
  refine ⟨W,T,incl,fun h => good.1 ((Submodule.Quotient.mk_eq_zero _).mp h),fun _ _ => rfl,?_⟩
  intro U stable y hy ny
  by_contra miss
  have le : U.comap W.mkQ ≤ W := by
    apply max.le_of_ge
    · exact ⟨miss,fun g z mem => stable g (W.mkQ z) mem⟩
    · intro z hz
      change W.mkQ z ∈ U
      rw [show W.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
      exact U.zero_mem
  obtain ⟨z,rfl⟩ := W.mkQ_surjective y
  exact ny ((Submodule.Quotient.mk_eq_zero _).mpr (le hy))

omit [Group G] in
theorem scalar_family [IsAlgClosed k] (T : G → End k V)
    (comm : ∀ a b y, T a (T b y) = T b (T a y)) (per : ∀ a, Periods (T a))
    (x : V) (nz : x ≠ 0) (h : Essential T x) (a : G) : ∃ c : k, ∀ y, T a y = c • y := by
  apply scalar (per a) x nz
  · intro c v nv ev
    let f := T a - c • LinearMap.id (R := k) (M := V)
    have kf (y : V) : y ∈ f.ker ↔ T a y = c • y := by
      simp [f,LinearMap.mem_ker,sub_eq_zero]
    apply (kf x).mp
    refine h f.ker (fun g y hy => ?_) v ((kf v).mpr ev) nv
    rw [kf,comm,(kf y).mp hy,map_smul]
  · intro c v ne
    let f := T a - c • LinearMap.id (R := k) (M := V)
    have nv : f v ≠ 0 := sub_ne_zero.mpr ne
    have stable (g : G) (y : V) (hy : y ∈ f.range) : T g y ∈ f.range := by
      obtain ⟨z,rfl⟩ := hy
      refine ⟨T g z,?_⟩
      change T a (T g z) - c • T g z = T g (T a z - c • z)
      rw [map_sub,map_smul,comm]
    exact h f.range stable (f v) ⟨v,rfl⟩ nv

/-- Each element has a period invertible in the coefficient field on
each individual vector. This is automatic on a smooth representation
when the element lies in a compact pro-r group and r is invertible. -/
def LocalPeriods : Prop :=
  ∀ g x, ∃ n : ℕ, (n : k) ≠ 0 ∧ ρ (g^n) x = x

variable [IsAlgClosed k]

theorem detect_above (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (x : V) (U : Submodule k V) (miss : x ∉ U) (stable : ∀ g y, y ∈ U → ρ g y ∈ U) :
    ∃ (χ : G →* kˣ) (W : Submodule k V), U ≤ W ∧ x ∉ W ∧ relations ρ χ ≤ W := by
  obtain ⟨W,T,sub,nx,desc,essential⟩ := quotient_avoiding ρ x U miss stable
  have tc (a b : G) (y : V ⧸ W) : T a (T b y) = T b (T a y) := by
    obtain ⟨v,rfl⟩ := W.mkQ_surjective y
    rw [desc,desc,desc,desc,← LinearEquiv.mul_apply,(comm a b).eq,LinearEquiv.mul_apply]
  have tp (a : G) : Periods (T a) := by
    intro y
    obtain ⟨v,rfl⟩ := W.mkQ_surjective y
    obtain ⟨n,hn,fix⟩ := per a v
    have power (m : ℕ) : (T a ^ m) (W.mkQ v) = W.mkQ (ρ (a^m) v) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',Module.End.mul_apply,ih,desc,pow_succ',map_mul,LinearEquiv.mul_apply]
    exact ⟨n,hn,by rw [power,fix]⟩
  choose c hc using scalar_family T tc tp (W.mkQ x) nx essential
  have act (g : G) (v : V) : W.mkQ (ρ g v) = c g • W.mkQ v :=
    (desc g v).symm.trans (hc g _)
  have one : c 1 = 1 := by
    apply smul_left_injective k nx
    simpa using (act 1 x).symm
  have mul (g h : G) : c (g*h) = c g * c h := by
    apply smul_left_injective k nx
    change c (g*h) • W.mkQ x = (c g * c h) • W.mkQ x
    rw [← act,map_mul,LinearEquiv.mul_apply,act,act,mul_smul]
  let χ : G →* kˣ := {
    toFun := fun g => ⟨c g,c g⁻¹,by rw [← mul,mul_inv_cancel,one],
      by rw [← mul,inv_mul_cancel,one]⟩
    map_one' := Units.ext one
    map_mul' := fun g h => Units.ext (mul g h)
  }
  have le : relations ρ χ ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,v⟩,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change W.mkQ (ρ g v - c g • v) = 0
    rw [map_sub,map_smul,act,sub_self]
  exact ⟨χ,W,sub,fun h => nx ((Submodule.Quotient.mk_eq_zero _).mpr h),le⟩

theorem detect (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (x : V) (nz : x ≠ 0) : ∃ χ : G →* kˣ, Occurs ρ χ x := by
  obtain ⟨χ,W,_,miss,le⟩ := detect_above ρ comm per x ⊥ (by simpa)
    (by intro g y h; simp only [Submodule.mem_bot] at *; rw [h,map_zero])
  exact ⟨χ,fun h => miss (le ((Submodule.Quotient.mk_eq_zero _).mp h))⟩

/-- If a shear moves the vector, some frequency of the original vector
is nontrivial on that very shear. -/
theorem detects_motion (comm : ∀ a b, Commute (ρ a) (ρ b)) (per : LocalPeriods ρ)
    (x : V) (a : G) (move : ρ a x ≠ x) :
    ∃ χ : G →* kˣ, Occurs ρ χ x ∧ χ a ≠ 1 := by
  obtain ⟨χ,h⟩ := detect ρ comm per _ (sub_ne_zero.mpr move)
  obtain ⟨f,nf,eq⟩ := (functional ρ χ _).mp h
  rw [map_sub,eq] at nf
  refine ⟨χ,(functional ρ χ x).mpr ⟨f,?_,eq⟩,?_⟩
  · intro z
    exact nf (by rw [z,mul_zero,sub_self])
  · intro one
    exact nf (by rw [one,Units.val_one,one_mul,sub_self])

end ACSP.Frequency
