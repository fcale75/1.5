import ACSP.InertBall
import ACSP.InertParameter

/-!
# Passing from the first simple space to the two spaces at inert places

The rational quaternion is chosen after the first space and its set
of places have been fixed. The finitely many places lost in reducing
this quaternion need not be known in advance.
-/
namespace ACSP.Balls
open ClassSet Filter Topology Quadratic
noncomputable section
variable {K L T k J : Type} [Group K] [Group L] [Group T] [Field k]
    [TopologicalSpace T] [TopologicalSpace K] {Δ : Subgroup T} {j : K →* T}
    {p : K →* L} {W : Submodule k (T → k)} {C : Counting J}
    {P : J → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]

structure LocalAction (j : K →* T) (p : K →* L) (Δ : Subgroup T)
    (θ : T ≃* T) (f : ℕ) where
  ct : Continuous θ
  rat : ∀ δ ∈ Δ, θ δ ∈ Δ
  u : K ≃* K
  comm : ∀ g, θ (j g) = j (u g)
  w : L ≃* L
  red : ∀ g, p (u g) = w (p g)
  conj : ∀ l, IsConj ((w l ^ (2^f : ℕ))^2) ((l⁻¹)^2)

variable [IsTopologicalGroup T] [CompactSpace K] [IsAlgClosed k] [CharP k 2]
    {D : ∀ q, Local k T (P q)} {f : ℕ} {θ : T ≃* T}

def Single (D : ∀ q, Local k T (P q)) (W : Submodule k (T → k)) : Set J :=
  {q | ∃ U, UnitBall (D q).i (D q).a (D q).axis (D q).d (D q).cl U ∧ W ≤ U}

def Pairs (D : ∀ q, Local k T (P q)) (θ : T ≃* T) (f : ℕ)
    (W Z : Submodule k (T → k)) : Set J :=
  {q | ∃ E : Conjugation (D q) θ, E.Inert f ∧ LocalPair (D q) (E.multiplier f) W Z}

theorem SimpleSpace.inert_family (H : SimpleSpace (action k j) W) (le : W ≤ functions k Δ)
    (compact : CompactClasses Δ) (cont : Continuous j)
    (onto : Function.Surjective p)
    (lim : ∀ g ∈ p.ker, Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1))
    (A : LocalAction j p Δ θ f) {S : Set J} (pos : C.Positive (Single D W ∩ S))
    (good : ∀ᶠ q in cofinite, q ∈ S → ∃ E : Conjugation (D q) θ, E.Inert f) :
    ∃ Z ≤ functions k Δ, Paired j W Z ∧
      (∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => w (θ t)^(2^f : ℕ)) ∧
      C.Positive (Pairs D θ f W Z ∩ S) := by
  obtain ⟨Z,lz,pair,tw⟩ := H.paired le compact cont p onto lim θ A.ct A.rat A.u A.comm A.w A.red f A.conj
  have hit : ∃ᶠ q in C.full, q ∈ Single D W ∩ S := C.frequently.mpr pos
  have := H.finite
  refine ⟨Z,lz,pair,tw,C.frequently.mp ((hit.and_eventually
    (good.filter_mono C.le_cofinite)).mono ?_)⟩
  rintro q ⟨⟨⟨U,hU,sub⟩,hs⟩,hq⟩
  obtain ⟨E,he⟩ := hq hs
  exact ⟨⟨E,he,E.pair he hU sub (fun z => (tw z).mp)⟩,hs⟩

variable {B A F M R : Type} [DivisionRing B] [TopologicalSpace A] [Field F]
    [NontriviallyNormedField M] [CharZero M] [CompleteSpace M] [Infinite R]

theorem SimpleSpace.choose_quaternion (H : SimpleSpace (action k j) W) (le : W ≤ functions k Δ)
    (compact : CompactClasses Δ) (cont : Continuous j)
    (onto : Function.Surjective p)
    (lim : ∀ g ∈ p.ker, Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1))
    (pos : C.Positive (Single D W))
    (r : B → A) (N : A → M) {U : Set A} {x : A} (near : U ∈ 𝓝 x)
    (ct : ContinuousAt N x) (nz : N x ≠ 0)
    (a : Bˣ → Fˣ) (v : R → Fˣ →* Multiplicative ℤ)
    (finite : ∀ b : Fˣ, ∀ᶠ q in cofinite, v q b = 1)
    (split : ∀ᶠ q in cofinite, Nonempty (SplitNorm r a (v q)))
    (inert : Fˣ → Set J) (θ : Bˣ → T ≃* T)
    (act : ∀ β, Quadratic.Admissible r N U x β → LocalAction j p Δ (θ β) f)
    (good : ∀ β, Quadratic.Admissible r N U x β →
      ∀ᶠ q in cofinite, q ∈ inert (a β) → ∃ E : Conjugation (D q) (θ β), E.Inert f)
    (chebotarev : ∀ {I : Type} (b : I → Fˣ) (L : Finset I), Independent b L →
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, C.count n {q | ∀ i ∈ L, q ∉ inert (b i)}
        ≤ ((1/2 : ℝ)^L.card + η) * C.total n) :
    ∃ β, Quadratic.Admissible r N U x β ∧ ∃ Z ≤ functions k Δ, Paired j W Z ∧
      (∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => w (θ β t)^(2^f : ℕ)) ∧
      C.Positive (Pairs D (θ β) f W Z ∩ inert (a β)) := by
  obtain ⟨β,hβ,many⟩ := parameter pos r N near ct nz a v finite split inert
    (fun _ => Set.univ) (by simp) chebotarev
  rw [Set.inter_univ] at many
  exact ⟨β,hβ,H.inert_family le compact cont onto lim (act β hβ) many (good β hβ)⟩

end
end ACSP.Balls
