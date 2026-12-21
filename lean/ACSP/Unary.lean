import ACSP.Neighbors
import ACSP.PrimeMatch

/-!
# The odd division case of Lemma 4.8

The level and the integral systems may depend on the image of the ball.
The lift only concerns functions on the original, full-at-p level.
The projection of such a function to either norm sign can have finer level.
-/
namespace ACSP.ClassSet
open Generation Hecke

variable {A G T Y k : Type*} [Group A] [Group G] [Group T]
    [Field k] [AddCommGroup Y] [Module k Y]
    {Γ U : Subgroup A} {Δ : Subgroup T} {e : T →* A} {i : G →* T}
    {ε : A → Bool} {ω : G →* Y ≃ₗ[k] Y} {φ : Y} {u : T}

/-- Fixedness of the ball propagates to all its translates. -/
theorem propagate (gen : Cyclic ω φ) (apart : ∀ g, u*i g = i g*u)
    (f : Y →ₗ[k] T → k) (eqv : ∀ g y t, f (ω g y) t = f y (t*i g))
    (fixed : ∀ t, f φ (t*u) = f φ t) : ∀ y t, f y (t*u) = f y t := by
  have eq : (right k u).toLinearMap.comp f = f := by
    apply LinearMap.ext_on_range gen
    intro g
    funext t
    change f (ω g φ) (t*u) = f (ω g φ) t
    rw [eqv,eqv,mul_assoc,apart,← mul_assoc,fixed]
  exact fun y t => congrFun (DFunLike.congr_fun eq y) t

/-- Data of the integral system at one fixed level. The coefficient field,
the good primes and their finite Hecke sums may all depend on the level.
W denotes wild inertia at the odd division place. -/
def Arithmetic (k : Type*) [Field k] (e : T →* A) (i : G →* T) (u : T)
    (Γ U : Subgroup A) (ε : A → Bool) : Prop :=
  ∃ (R K L Q I W : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Field K)
    (_ : Algebra R K) (_ : IsFractionRing R K) (_ : AddCommGroup L) (_ : Module R L)
    (_ : Finite I) (_ : DecidableEq I) (_ : Group W)
    (σ : R →+* k) (red : L →ₛₗ[σ] A → k) (S : Q → Finset A) (sign : Q → Bool)
    (D : Systems σ (algebraMap R K) red (fun q => neighbors k (S q)) I W)
    (U₀ : L →ₗ[R] L) (basis : I → L),
    (∀ x : A → k, (∀ γ ∈ Γ, ∀ w ∈ U, ∀ a, x (γ*a*w) = x a) → ∃ v, red v = x) ∧
    (∀ z, red (U₀ z) = right k (e u) (red z)) ∧ ScalarDepth D U₀ ∧
    (∀ q, ∀ d ∈ S q, d*e u = e u*d) ∧
    (∀ q g, ∀ d ∈ S q, d*e (i g) = e (i g)*d) ∧
    (∀ q, ∀ d ∈ S q, ε d = sign q) ∧
    (∀ i j, D.coord i (basis j) = if i = j then 1 else 0) ∧ AllPrecisions D sign

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace T]
    {P : Type*} [Field P] [TopologicalSpace P]
    [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
    {θ : Bool → G ≃* G} {H : Subgroup G}

/-- Apply the Hecke comparison to the actual extension and its actual
projections. Only the good neighbor sums use strong approximation. -/
theorem ball_fixed (pair : Marks.Pair P (twists ω θ))
    (ap : Approximation e i Δ Γ) (sgn : Sign e Γ ε) (conj : Conjugations e U i H ε θ)
    (op : IsOpen (U : Set A)) (arith : Arithmetic k e i u Γ U ε)
    (gen : Cyclic ω φ) (ball : ∀ h ∈ H, ω h φ = φ)
    (f : Y →ₗ[k] T → k) (eqv : ∀ g y t, f (ω g y) t = f y (t*i g))
    {x : A → k} (ex : Extends e Γ U (f φ) x) : ∀ t, f φ (t*u) = f φ t := by
  obtain ⟨R,K,L,Q,I,W,_,_,_,_,_,_,_,_,_,_,σ,red,S,sign,D,U₀,basis,
    lift,compat,depth,away,awayP,same,dual,primes⟩ := arith
  obtain ⟨v,rfl⟩ := lift x (fun _ h _ h' => ex.invariant h h')
  have marks := marked sgn conj gen ball f eqv ex
  have localFix := Marks.compared_fixed pair (action k (e.comp i)) (red v)
    (fun q => neighbors k (S q)) (project k ε) (project_sum ε) marks
    (fun q g => commute (awayP q g)) sign
    (fun q s => move_sign sgn (same q) s (red v)) (paired_operators D v basis dual sign primes)
  have full := fixed_of_neighbors D U₀ (right k (e u)).toLinearMap compat depth
    (fun q => commute (away q)) v (fun q => fixed_away ap ex op _ (localFix q) u)
  intro t
  have val : red v (e t * e u) = red v (e t) := congrFun full (e t)
  rwa [← map_mul,ex.restrict,ex.restrict] at val

/-- Choose the coarse stabilizer of the function and a fine level with
the specified norm and Hecke properties. This input only concerns a
single function spherical at p. -/
def Levels {N : Type*} [CommGroup N] (k : Type*) [Field k] (ν : A →* N)
    (e : T →* A) (i : G →* T) (u : T) (Γ : Subgroup A) (Δ : Subgroup T)
    (H : Subgroup G) (ε : A → Bool) (θ : Bool → G ≃* G) : Prop :=
  ∀ b : T → k, IsLocallyConstant b → (∀ δ ∈ Δ, ∀ t, b (δ*t) = b t) →
    (∀ h ∈ H, ∀ t, b (t*i h) = b t) →
      ∃ (W : Subgroup T) (V U : Subgroup A),
        (∀ w ∈ W, ∀ t, b (t*w) = b t) ∧ Level e ν Γ U V Δ W ∧
        IsOpen (U : Set A) ∧ Conjugations e U i H ε θ ∧ Arithmetic k e i u Γ U ε

open Filter Topology

/-- Lemma 4.8 for a principal norm-one unit at an odd division place.
The local model is specified by its action formulas. The arithmetic
hypotheses are separated from the function being tested. -/
theorem unary {N : Type*} [CommGroup N] {ν : A →* N} [NeBot (𝓝[≠] (0 : P))]
    (pair : Marks.Pair P (twists ω θ))
    (ap : Approximation e i Δ Γ) (sgn : Sign e Γ ε)
    (levels : Levels k ν e i u Γ Δ H ε θ) (apart : ∀ g, u*i g = i g*u)
    (ball : ∀ h ∈ H, ω h φ = φ) (nz : pair.c false ≠ 0)
    (lc : ∀ y, IsLocallyConstant (pair.val y))
    (ev : ∀ y x, pair.val y (-x) = pair.val y x) (origin : pair.val φ 0 ≠ 0)
    (dilate : ∀ a : P, a ≠ 0 → ∃ g : G, ∃ c : k, c ≠ 0 ∧
      ∀ x, pair.val (twists ω θ false g φ) x = c * pair.val φ (a*x)) :
    OddDivision.Unary Δ i u ω := by
  have gen : Cyclic ω φ := by
    have h := ball_cyclic pair φ false nz lc ev origin dilate
    apply top_unique
    rw [← show Submodule.span k (Set.range (fun g => twists ω θ false g φ)) = ⊤ from h]
    apply Submodule.span_mono
    rintro _ ⟨g,rfl⟩
    exact ⟨θ false g,rfl⟩
  intro f smooth rational eqv
  have spherical (h : G) (hh : h ∈ H) (t : T) : f φ (t*i h) = f φ t := by
    rw [← eqv,ball h hh]
  obtain ⟨W,V,U,stable,level,op,conj,arith⟩ :=
    levels (f φ) (smooth φ) (rational φ) spherical
  obtain ⟨x,ex⟩ := extend level (f φ) (rational φ) stable
  exact propagate gen apart f eqv
    (ball_fixed pair ap sgn conj op arith gen ball f eqv ex)

end ACSP.ClassSet
