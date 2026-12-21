import ACSP.LiftResidueSquare
import ACSP.ChoiceOfPlaces

/-!
# The conjugating quaternion and the quadratic field

Valuations at the good places suffice to choose independent
classes. The same Frobenius elements serve for this choice and
for the later argument with residual representations.
-/
namespace ACSP.Balls
open ClassSet TwoLines Filter Topology NumberField IsDedekindDomain
noncomputable section
variable {F Ω J : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    {place : J → Place F} {frob : Place F → Gal(Ω/F)} {C : Counting J}

theorem outside_divisor (inj : Function.Injective place) (a : Fˣ) :
    ∀ᶠ q in cofinite, (place q).valuationOfNeZero a = 1 := by
  have sub : Tendsto place cofinite cofinite := by
    intro U h
    exact mem_cofinite.mpr ((mem_cofinite.mp h).preimage inj.injOn)
  filter_upwards [sub.eventually
    (FractionalIdeal.finite_factors (toPrincipalIdeal (𝓞 F) F a).val)] with q hq
  rw [SquareClasses.principal_count,neg_eq_zero] at hq
  exact Multiplicative.toAdd.injective hq

theorem infinite_of_positive {S : Set J} (h : C.Positive S) : Infinite J := by
  constructor
  intro fin
  have hit : ∃ᶠ q in C.full, q ∈ S := C.frequently.mpr h
  have miss : ∀ᶠ q in C.full, q ∉ S :=
    C.le_cofinite (mem_cofinite.mpr (Set.toFinite _))
  exact hit miss

variable {K L T k : Type} [Group K] [Group L] [Group T] [Field k]
    [TopologicalSpace T] [TopologicalSpace K] {Δ : Subgroup T} {j : K →* T}
    {p : K →* L} {W : Submodule k (T → k)}
    {P : J → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    [IsTopologicalGroup T] [CompactSpace K] [IsAlgClosed k] [CharP k 2]
    {D : ∀ q, Local k T (P q)} {f : ℕ}
    {B A M : Type} [DivisionRing B] [TopologicalSpace A]
    [NontriviallyNormedField M] [CharZero M] [CompleteSpace M]
    {Y : Place F → Type} [∀ q, Group (Y q)] {loc : ∀ q, Y q →* Gal(Ω/F)}

theorem SimpleSpace.positive_twist (H : SimpleSpace (action k j) W) (le : W ≤ functions k Δ)
    (compact : CompactClasses Δ) (cont : Continuous j)
    (onto : Function.Surjective p)
    (lim : ∀ g ∈ p.ker, Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1))
    (pos : C.Positive (Single D W))
    (r : B → A) (N : A → M) {U : Set A} {x : A} (near : U ∈ 𝓝 x)
    (ct : ContinuousAt N x) (nz : N x ≠ 0)
    (a : Bˣ → Fˣ) (θ : Bˣ → T ≃* T)
    (inj : Function.Injective place) (ch : C.Chebotarev (fun q => frob (place q)))
    (sign : Signs F Ω)
    (split : ∀ᶠ q in cofinite, Nonempty (Quadratic.SplitNorm r a (place q).valuationOfNeZero))
    (act : ∀ β, Quadratic.Admissible r N U x β → LocalAction j p Δ (θ β) f)
    (coord : ∀ β, Quadratic.Admissible r N U x β → ∀ᶠ q in cofinite,
      (∀ y : P q, y ∈ (D q).d.O ↔ ‖y‖ ≤ 1) ∧ frob (place q) ∈ (loc (place q)).range ∧
      ∃ (E : Conjugation (D q) (θ β)) (Hq : LocalEmbedding (loc (place q)) (P q)),
        Hq.base (a β).val = -E.multiplier f) :
    ∃ β, Quadratic.Admissible r N U x β ∧ ∃ Z ≤ functions k Δ, Paired j W Z ∧
      (∀ z, z ∈ Z ↔ ∃ w ∈ W, z = fun t => w (θ β t)^(2^f : ℕ)) ∧
      C.Positive (Pairs D (θ β) f W Z ∩ sign.inert (fun q => frob (place q)) (a β)) := by
  let _ := infinite_of_positive pos
  refine H.choose_quaternion le compact cont onto lim pos r N near ct nz a
    (fun q => (place q).valuationOfNeZero) (outside_divisor inj) split _ θ act ?_
    (fun b L => sign.chebotarev ch b L)
  intro β hβ
  filter_upwards [coord β hβ] with q hq
  obtain ⟨ring,lift,E,Hq,det⟩ := hq
  exact fun inert => ⟨E,E.inert_of_frobenius f ring Hq det lift (sign.root _) inert⟩

end
end ACSP.Balls
