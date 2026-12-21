import ACSP.LocalRadicand

/-!
# The division case in the parity argument

Even valuation permits a norm unit cancelling the unit part of
−2^f. After approximation this still gives a split quadratic
algebra at r. Reciprocity is applied with the same exceptional
set and the same prime t at every depth.
-/
namespace ACSP.TwoLines
open IsDiscreteValuationRing
noncomputable section

theorem initial_norm {R H X : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] [Field H]
    (ι : R →+* H) (nr : X → H) (V : Set X)
    (onto : ∀ u : Rˣ, ∃ x ∈ V, nr x = ι u.val)
    (f : ℕ) (even : Even (f * (addVal R 2).toNat)) :
    ∃ x ∈ V, IsSquare (-((2:H)^f * nr x)) := by
  obtain ⟨t,ht⟩ := exists_irreducible R
  obtain ⟨n,u,eq⟩ := eq_unit_mul_pow_irreducible (neg_ne_zero.mpr (pow_ne_zero f
    (two_ne_zero : (2:R) ≠ 0))) ht
  have h := congrArg ENat.toNat (addVal_def _ u ht n eq)
  rw [← neg_one_mul,addVal_mul,addVal_eq_zero_iff.mpr isUnit_one.neg,zero_add,
    addVal_pow,nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast,ENat.toNat_natCast] at h
  obtain ⟨m,hm⟩ := (show Even n from h ▸ even)
  obtain ⟨x,hx,hn⟩ := onto u⁻¹
  refine ⟨x,hx,(isSquare_iff_exists_sq _).mpr ⟨ι t ^ m,?_⟩⟩
  have id : (-(2:R)^f) * u.inv = (t^m)^2 := by
    rw [eq,hm,pow_add,mul_comm u.val, mul_assoc,u.val_inv,mul_one,pow_two]
  rw [hn,← neg_mul]
  have hι := congrArg ι id
  rw [map_mul,map_neg,map_pow,map_ofNat,map_pow,map_pow] at hι
  exact hι

structure ArtinInput (k : Type) [Field k] {G W Y : Type} [Group G] [TopologicalSpace G]
    [Group W] [Group Y] {ε : Quadratic G} {j : W →* G} {r : Y →* G}
    (N : Subgroup G) (I : Subgroup W)
    (split : ∀ g, ε (j g) = 1) (atR : ∀ g, ε (r g) = 1) (p : ℕ) where
  [prime : Fact p.Prime]
  J : Type
  [fin : Fintype J]
  D : PrimeGenerator p
  E : J → Exceptional p
  law : Reciprocity k N I split atR D E

/-- Only a bound on the images of wild inertia for the ratios of
the two inducing characters is needed in the division case. -/
def WildBound (k : Type) [Field k] {G W Y : Type} [Group G] [TopologicalSpace G]
    [Group W] [Group Y] {ε : Quadratic G} {j : W →* G} {r : Y →* G}
    (N : Subgroup G) (I : Subgroup W)
    (split : ∀ g, ε (j g) = 1) (_atR : ∀ g, ε (r g) = 1) : Prop :=
  ∃ d : ℕ, ∀ ξ : ε.ker →* kˣ, Anti ε N r ξ → ∀ w ∈ I,
    orderOf (ξ (above ε j split w)) ≤ d

theorem ArtinInput.bound {k : Type} [Field k] {G W Y : Type} [Group G] [TopologicalSpace G]
    [Group W] [Group Y] {ε : Quadratic G} {j : W →* G} {r : Y →* G}
    {N : Subgroup G} {I : Subgroup W}
    {split : ∀ g, ε (j g) = 1} {atR : ∀ g, ε (r g) = 1} {p : ℕ}
    (A : ArtinInput k N I split atR p) (odd : p ≠ 2) :
    WildBound k N I split atR := by
  let _ := A.prime
  let _ := A.fin
  exact A.law.uniform odd

end
end ACSP.TwoLines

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


variable {B X H L G : Type} [DivisionRing B] [TopologicalSpace X]
    [NontriviallyNormedField H] [CharZero H] [CompleteSpace H]
    [TopologicalSpace K] [CompactSpace K] [Group L] [Group G] [Group.IsPerfect G]
    {r : B → X} {nr : X → H} {x : X} {U : Set X}
    {a : Bˣ → Fˣ} {θ₀ : Bˣ → T ≃* T} {p : K →* L} {i : G →* T}

variable [CharP k 2] [IsAlgClosed k]

variable {Y₂ : Type} [Group Y₂] {j₂ : Y₂ →* Gal(Ω/F)}

theorem ParityInput.division_case (L₂ : LocalEmbedding j₂ H)
    (A₀ : ParityInput (E := E) C D δ π e ν Γ Δ s j p i place frob prime I loc wild
      r nr x U f a θ₀ (TraceZero j₂))
    (square : IsSquare (-((2:H)^f * nr x)))
    (det : ∀ β, L₂.base (a β).val = -((2:H)^f * nr (r β)))
    (law : ∀ β, Quadratic.Admissible r nr U x β → ∀ ε, RootCharacter ε (a β) →
      IsLocallyConstant ε → ∀ S : Set (Place F), S.Finite → ∀ t ∈ S, prime t ≠ 2 → DegreeOneAt t (prime t) →
      (∀ q ∈ S, q ≠ t → prime q ≠ prime t) →
      ∀ (split : ∀ g, ε (loc t g) = 1) (atR : ∀ g, ε (j₂ g) = 1),
        WildBound k (outside I S) (wild t) split atR) :
    ¬ HasBall C D Δ := by
  intro hb
  obtain ⟨β,ok,ε,root,lc,S,t,fin,mem,odd,degree,fresh,split,large⟩ := A₀.large hb
  have atR := root.trivial_at ok f L₂ (det β) square
  obtain ⟨d,bd⟩ := law β ok ε root lc S fin t mem odd degree fresh split atR
  obtain ⟨ξ,h,w,hw,big⟩ := large.character split (d+1)
  exact (Nat.not_succ_le_self d) (big.trans (bd ξ h w hw))

end
end ACSP.Balls
