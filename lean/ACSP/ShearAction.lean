import ACSP.ShearLevel
import ACSP.OnePrime

/-!
# Translating the projected vector at every place above t

For each diagonal frequency, the compact set is fixed before choosing
the vector. Smoothness then gives all sufficiently large depths. The
finite set of places admits a common odd depth.
-/
namespace ACSP.Shear
open Matrix Filter Topology
open scoped Matrix

variable {P G k V : Type*} [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V)

/-- Coordinates chosen after diagonalizing the frequency. Only the
relations on the indicated group elements are needed. Values of the
coordinate maps outside their matrix domains play no role. -/
structure Chart (P G : Type*) [Field P] [TopologicalSpace P] [Group G]
    (t : P) (K : Set (Mat P)) where
  a : P
  b : P
  c : P
  ha : a ≠ 0
  hb : b ≠ 0
  levi : Mat P → G
  shear : Mat P → G
  one : levi 1 = 1
  relation : ∀ n, ∀ X ∈ K,
    (shear (Z t n (R a b)))⁻¹ * levi (g t n X) * shear (Z t n (R a b)) =
      shear (diff t n (R a b) X) * levi (g t n X)

variable {t : P} {K : Set (Mat P)} (ψ : P → kˣ)

theorem local_eigen [NeZero (2 : P)] (ht : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (compact : IsCompact K)
    (lc : IsLocallyConstant ψ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (C : Chart P G t K) (x : V)
    (smooth : ∀ᶠ M in 𝓝 (1 : Mat P), ρ (C.levi M) x = x)
    (projected : ∀ n, ∀ X ∈ K,
      ρ (C.shear (diff t n (R C.a C.b) X)) x =
        (ψ (trace (D C.a C.b C.c * diff t n (R C.a C.b) X)) : k) • x) :
    ∀ᶠ n : ℕ in atTop, ∀ X ∈ K,
      ρ (C.levi (g t n X)) (ρ (C.shear (Z t n (R C.a C.b))) x) =
        (ψ ((X 0 0 - X 1 1)/t) : k) • ρ (C.shear (Z t n (R C.a C.b))) x := by
  obtain ⟨U,sub,op,one⟩ := mem_nhds_iff.mp smooth
  filter_upwards [stabilizer lim compact op one,
    character C.ha C.hb ht lim compact C.c ψ lc add] with n fixed eq X hX
  let z := C.shear (Z t n (R C.a C.b))
  have fix : ρ (C.levi (g t n X)) x = x := sub (fixed X hX)
  have e : C.levi (g t n X) * z =
      z * (C.shear (diff t n (R C.a C.b) X) * C.levi (g t n X)) := by
    rw [← C.relation n X hX,mul_assoc _ (C.levi _),mul_inv_cancel_left]
  rw [← LinearEquiv.mul_apply,← map_mul,e,map_mul,map_mul,LinearEquiv.mul_apply,
    LinearEquiv.mul_apply,fix,projected n X hX,eq X hX,map_smul]

variable {I : Type*}

/-- Combine the local translations. The extra assertion about elements
commuting with all translations lets the induction proceed in any order. -/
theorem combine {Y : Type*} (S : Finset I) (z : I → G) (j : I → Y → G)
    (κ : I → Y → k) (x : V)
    (away : ∀ i ∈ S, ∀ h ∈ S, i ≠ h → (∀ y, Commute (z i) (j h y)) ∧ Commute (z i) (z h))
    (each : ∀ i ∈ S, ∀ y, ρ (j i y) (ρ (z i) x) = κ i y • ρ (z i) x) :
    ∃ u : G, (∀ i ∈ S, ∀ y, ρ (j i y) (ρ u x) = κ i y • ρ u x) ∧
      ∀ h, (∀ i ∈ S, Commute h (z i)) → Commute h u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun h _ => Commute.one_right h⟩
  | @insert i S out ih =>
    have sub := Finset.subset_insert i S
    have hi := Finset.mem_insert_self i S
    obtain ⟨u,prior,central⟩ := ih (fun a ha b hb => away a (sub ha) b (sub hb))
      (fun a ha => each a (sub ha))
    refine ⟨z i * u,?_,fun h comm => (comm i hi).mul_right (central h (fun a ha => comm a (sub ha)))⟩
    intro h hh y
    rcases Finset.mem_insert.mp hh with rfl | mem
    · have move := central (z h) (fun a ha => (away h hi a (sub ha)
        (fun e => out (e.symm ▸ ha))).2)
      have c := central (j h y) (fun a ha => ((away a (sub ha) h hi
        (fun e => out (e ▸ ha))).1 y).symm)
      rw [move.eq,map_mul,LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,
        c.eq,map_mul,LinearEquiv.mul_apply,each h hi y,map_smul]
    · have c := (away i hi h (sub mem) (fun e => out (e.symm ▸ mem))).1 y
      rw [map_mul,LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,
        ← c.eq,map_mul,LinearEquiv.mul_apply,prior h mem y,map_smul]

/-- One odd depth works at all the places. -/
theorem simultaneous [NeZero (2 : P)] (ht : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (compact : IsCompact K)
    (lc : IsLocallyConstant ψ) (add : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (S : Finset I) (C : I → Chart P G t K) (x : V)
    (smooth : ∀ i ∈ S, ∀ᶠ M in 𝓝 (1 : Mat P), ρ ((C i).levi M) x = x)
    (projected : ∀ i ∈ S, ∀ n, ∀ X ∈ K,
      ρ ((C i).shear (diff t n (R (C i).a (C i).b) X)) x =
        (ψ (trace (D (C i).a (C i).b (C i).c * diff t n (R (C i).a (C i).b) X)) : k) • x)
    (away : ∀ i ∈ S, ∀ h ∈ S, i ≠ h → ∀ n,
      let z := (C i).shear (Z t n (R (C i).a (C i).b))
      (∀ X ∈ K, Commute z ((C h).levi (g t n X))) ∧
        Commute z ((C h).shear (Z t n (R (C h).a (C h).b)))) :
    ∃ (n : ℕ) (u : G), Odd (n+1) ∧ ∀ i ∈ S, ∀ X ∈ K,
      ρ ((C i).levi (g t n X)) (ρ u x) = (ψ ((X 0 0 - X 1 1)/t) : k) • ρ u x := by
  have all : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ X ∈ K,
      ρ ((C i).levi (g t n X)) (ρ ((C i).shear (Z t n (R (C i).a (C i).b))) x) =
        (ψ ((X 0 0 - X 1 1)/t) : k) • ρ ((C i).shear (Z t n (R (C i).a (C i).b))) x :=
    (eventually_all_finite S.finite_toSet).mpr (fun i hi =>
      local_eigen ρ ψ ht lim compact lc add (C i) x (smooth i hi) (projected i hi))
  obtain ⟨m,hm⟩ := eventually_atTop.mp all
  let n := 2*m
  have hn : m ≤ n := by unfold n; omega
  obtain ⟨u,h,_⟩ := combine ρ S (fun i => (C i).shear (Z t n (R (C i).a (C i).b)))
    (fun i (X : K) => (C i).levi (g t n X.val))
    (fun _ (X : K) => (ψ ((X.val 0 0 - X.val 1 1)/t) : k)) x
    (fun i hi j hj ne => ⟨fun X => (away i hi j hj ne n).1 X.val X.property,
      (away i hi j hj ne n).2⟩)
    (fun i hi X => hm n hn i hi X.val X.property)
  exact ⟨n,u,⟨m,rfl⟩,fun i hi X hX => h i hi ⟨X,hX⟩⟩

end ACSP.Shear
