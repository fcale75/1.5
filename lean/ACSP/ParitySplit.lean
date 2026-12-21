import ACSP.LocalRadicand
import ACSP.OddDiagonalFlat

/-!
# The split case in the parity argument

Use the identity as the original norm-one choice at r. The
finite flat comparison is required for the original residual
representation in the classical input. All choices of the
conjugating quaternion use the same local square root of −2^f.
-/
namespace ACSP.TwoLines
open IsDiscreteValuationRing
noncomputable section

variable {R S Ω W : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Field Ω] [Algebra R Ω] [Group W]

structure RootOrder (S : Type) [CommRing S] [Algebra R S]
    (τ : W →* (Ω ≃ₐ[R] Ω)) (f : ℕ) where
  ι : S →ₐ[R] Ω
  inj : Function.Injective ι
  base : Function.Injective (algebraMap R Ω)
  rational : ∀ z, IsIntegral R z → (∀ g, τ g z = z) → ∃ a, algebraMap R Ω a = z
  t : Ω
  root : t^2 = algebraMap R Ω (-(2:R)^f)
  integral : ∀ z, (∃ s, ι s = z) ↔ IsIntegral R z ∧ ∀ g, τ g t = t → τ g z = z

variable {G : Type} [Group G] {j : W →* G} {ε : Quadratic G}
    {τ : W →* (Ω ≃ₐ[R] Ω)} {f : ℕ}

theorem RootOrder.data (H : RootOrder S τ f) (odd : Odd (f * (addVal R 2).toNat))
    (act : ∀ g, ε (j g) = 1 ↔ τ g H.t = H.t) :
    Nonempty (QuadraticData S τ ε j) := by
  refine ⟨⟨H.ι,H.inj,H.base,H.rational,?_,_,odd_radicand f odd,H.t,H.root,act⟩⟩
  intro z
  simp only [H.integral,act]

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

open IsDiscreteValuationRing
variable {R S₂ Y₂ : Type} [Group Y₂] [TopologicalSpace Y₂]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S₂] [Algebra R S₂]
    {j₂ : Y₂ →* Gal(Ω/F)}

theorem ParityInput.split_case (L₂ : LocalEmbedding j₂ H)
    [Algebra R L₂.L] (τ : Y₂ →* (L₂.L ≃ₐ[R] L₂.L))
    (same : ∀ g z, τ g z = L₂.τ g z)
    (O : RootOrder S₂ τ f) (odd : Odd (f * (addVal R 2).toNat))
    (ct : Continuous j₂) (rings : IntegerRings τ)
    (A₀ : ParityInput (E := E) C D δ π e ν Γ Δ s j p i place frob prime I loc wild
      r nr x U f a θ₀ (HasModel τ j₂))
    (one : nr x = 1) (det : ∀ β, L₂.base (a β).val = -((2:H)^f * nr (r β))) :
    ¬ HasBall C D Δ := by
  intro hb
  obtain ⟨β,ok,ε,root,_,q,t,_,_,_,_,_,_,large⟩ := A₀.large hb
  obtain ⟨u,ne,eq⟩ := local_class ok f L₂ (det β)
  rw [one,mul_one] at eq
  have sq : O.t^2 = algebraMap H L₂.L (-(2:H)^f) := by
    rw [O.root,map_neg,map_pow,map_ofNat,map_neg,map_pow,map_ofNat]
  have action := root.rescale L₂ _ _ ne eq O.t sq
  obtain ⟨data⟩ := O.data (ε := ε) (j := j₂) odd (by simpa only [same] using action)
  exact Unbounded.split_by_product data ct rings large

end
end ACSP.Balls

