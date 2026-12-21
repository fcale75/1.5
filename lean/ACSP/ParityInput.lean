import ACSP.TwistLevels

/-!
# From a nonconstant function with the ball relations to the Galois family

The inputs allow the exceptional set to be selected after the two
spaces are known. They do not specify a choice of quaternion, a
positive-density set of inert primes, any distinguished characters
at the auxiliary primes, or any system of residual eigenvalues.
-/
namespace ACSP.Balls
open Topology NumberField IsDedekindDomain Filter TwoLines Matrix ClassSet
open scoped Matrix
noncomputable section

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsGalois F Ω] [IsAlgClosed Ω] [CharZero Ω]
    {ε : TwoLines.Quadratic Gal(Ω/F)} {frob : Place F → Gal(Ω/F)}
    {good S₀ : Set (Place F)} {prime : Place F → ℕ}
    {Y : Place F → Type} [∀ q, Group (Y q)] {loc : ∀ q, Y q →* Gal(Ω/F)}
    {wild : ∀ q, Subgroup (Y q)} {I : Place F → Subgroup Gal(Ω/F)}
    {E : Place F → Type} [∀ q, NontriviallyNormedField (E q)]
    [∀ q, CharZero (E q)] [∀ q, CompleteSpace (E q)]
    {N : Type} [CommGroup N] {δ : Fˣ →* N} {π : ∀ q, N →* (E q)ˣ}

variable {Q : Type} {place : Q → Place F}

variable {A T k K : Type} [Group A] [Group T] [Group K] [Field k]
    [TopologicalSpace T] [IsTopologicalGroup T] [TopologicalSpace A] [IsTopologicalGroup A]
    {Δ : Subgroup T} {Γ : Subgroup A} {e : T →* A} {s : N →* A} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    {D : ∀ q, Local k T (P q)} {C : Counting Q} {S : Set Q}
    {W Z : Submodule k (T → k)} {j : K →* T} {θ : T ≃* T} {f : ℕ}
    {M : (Gal(Ω/F) →* GL (Fin 2) k) → Prop}


def HasBall (C : Counting Q) (D : ∀ q, Local k T (P q)) (Δ : Subgroup T) : Prop :=
  ∃ b ∈ functions k Δ, Varies b ∧
    C.Positive {q | ∃ U, UnitBall (D q).i (D q).a (D q).axis (D q).d (D q).cl U ∧ b ∈ U}

variable {B X H L G : Type} [DivisionRing B] [TopologicalSpace X]
    [NontriviallyNormedField H] [CharZero H] [CompleteSpace H]
    [TopologicalSpace K] [CompactSpace K] [Group L] [Group G] [Group.IsPerfect G]
    {r : B → X} {nr : X → H} {x : X} {U : Set X}
    {a : Bˣ → Fˣ} {θ₀ : Bˣ → T ≃* T} {p : K →* L} {i : G →* T}

structure ParityInput (C : Counting Q) (D : ∀ q, Local k T (P q))
    (δ : Fˣ →* N) (π : ∀ q, N →* (E q)ˣ) (e : T →* A) (ν : A →* N)
    (Γ : Subgroup A) (Δ : Subgroup T) (s : N →* A) (j : K →* T) (p : K →* L) (i : G →* T)
    (place : Q → Place F) (frob : Place F → Gal(Ω/F))
    (prime : Place F → ℕ) (I : Place F → Subgroup Gal(Ω/F))
    (loc : ∀ q, Y q →* Gal(Ω/F)) (wild : ∀ q, Subgroup (Y q))
    (r : B → X) (nr : X → H) (x : X) (U : Set X) (f : ℕ)
    (a : Bˣ → Fˣ) (θ₀ : Bˣ → T ≃* T) (M : (Gal(Ω/F) →* GL (Fin 2) k) → Prop) where
  compact : CompactClasses Δ
  cont : Continuous j
  strong : Dense {t : T | ∃ γ ∈ Δ, ∃ g, t = γ * i g}
  comm : ∀ g h, Commute (i g) (j h)
  away : ∀ᶠ q in cofinite, (∀ g l, Commute ((D q).i l) (i g)) ∧
    (∀ h l, Commute ((D q).i l) (j h))
  onto : Function.Surjective p
  lim : ∀ g ∈ p.ker, Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1)
  near : U ∈ 𝓝 x
  ct : ContinuousAt nr x
  nz : nr x ≠ 0
  inj : Function.Injective place
  ch : C.Chebotarev (fun q => frob (place q))
  split : ∀ᶠ q in cofinite, Nonempty (Quadratic.SplitNorm r a (place q).valuationOfNeZero)
  act : ∀ β, Quadratic.Admissible r nr U x β → LocalAction j p Δ (θ₀ β) f
  coord : ∀ β, Quadratic.Admissible r nr U x β → ∀ᶠ q in cofinite,
    (∀ y : P q, y ∈ (D q).d.O ↔ ‖y‖ ≤ 1) ∧ frob (place q) ∈ (loc (place q)).range ∧
    ∃ (E : Conjugation (D q) (θ₀ β)) (Hq : LocalEmbedding (loc (place q)) (P q)),
      Hq.base (a β).val = -E.multiplier f
  levels : ∀ β, Quadratic.Admissible r nr U x β →
    ∀ W ≤ functions k Δ, ∀ Z ≤ functions k Δ, Paired j W Z →
    (∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => w (θ₀ β t)^(2^f : ℕ)) →
    ∀ ε, RootCharacter ε (a β) → IsLocallyConstant ε →
      Nonempty (TwistLevels (E := E) (a β) ε δ π e ν Γ Δ s j W Z (θ₀ β) f
        place frob D prime I loc wild M)

variable [CharP k 2] [IsAlgClosed k]

theorem ParityInput.large
    (A₀ : ParityInput (E := E) C D δ π e ν Γ Δ s j p i place frob prime I loc wild
      r nr x U f a θ₀ M) (hb : HasBall C D Δ) :
    ∃ β, Quadratic.Admissible r nr U x β ∧ ∃ ε, RootCharacter ε (a β) ∧
      IsLocallyConstant ε ∧ LargeAtPrime ε prime I loc wild M := by
  obtain ⟨b,mem,var,pos⟩ := hb
  obtain ⟨W,le,simple,many⟩ := first_space A₀.compact A₀.cont A₀.strong A₀.comm D A₀.away mem var pos
  let χ := signs F Ω
  obtain ⟨β,ok,Z,lz,pair,tw,hit⟩ := simple.positive_twist le A₀.compact A₀.cont
    A₀.onto A₀.lim (show C.Positive (Single D W) from many) r nr A₀.near A₀.ct A₀.nz a θ₀
    A₀.inj A₀.ch χ A₀.split A₀.act A₀.coord
  obtain ⟨levels⟩ := A₀.levels β ok W le Z lz pair tw _ (χ.root _) (χ.lc _)
  exact ⟨β,ok,χ.χ (a β),χ.root _,χ.lc _,
    pair.large_at_prime le lz tw hit A₀.inj A₀.ch (χ.root _) (χ.lc _) levels⟩

end
end ACSP.Balls
