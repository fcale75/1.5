import ACSP.TwistFunctions

/-!
# The invariant pairing on the two spaces of functions

Descend both actions to the same quotient of the compact group.
The conjugation by the rational quaternion need only induce the
specified automorphism on that quotient.
-/
namespace ACSP.Balls
open ClassSet Module Filter Topology
noncomputable section
variable {T K k L V : Type} [Group T] [Group K] [Group L] [Field k]
    [AddCommGroup V] [Module k V] {W W' : Submodule k (T → k)} {j : K →* T}

def asRep (ρ : L →* V ≃ₗ[k] V) : Representation k L V where
  toFun l := (ρ l).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' := by intro g h; rw [map_mul]; rfl

theorem SimpleSpace.simple_rep (H : SimpleSpace (action k j) W)
    {p : K →* L} (ρ : L →* W ≃ₗ[k] W)
    (eq : ∀ g : K, ∀ y : W, (ρ (p g) y).val = right k (j g) y.val) :
    Representation.IsIrreducible (asRep ρ) := by
  have := Submodule.nontrivial_iff_ne_bot.mpr H.ne
  apply SimpleTrace.irreducible
  intro U st ne
  have inj := Submodule.map_injective_of_injective W.injective_subtype
  apply inj
  rw [Submodule.map_subtype_top]
  apply H.simple
  · rintro _ ⟨y,_,rfl⟩
    exact y.property
  · rintro g _ ⟨y,hy,rfl⟩
    exact ⟨_,st (p g) y hy,eq g y⟩
  · exact fun h => ne (inj (h.trans (Submodule.map_bot _).symm))

def SimpleSpace.act (H : SimpleSpace (action k j) W) : K →* W ≃ₗ[k] W :=
  Shear.restrict (action k j) W H.stable

structure Paired (j : K →* T) (W W' : Submodule k (T → k)) : Prop where
  first : SimpleSpace (action k j) W
  second : SimpleSpace (action k j) W'
  dual : ∃ d : Dual k W ≃ₗ[k] W', ∀ g : K, ∀ φ : Dual k W,
    d (φ.comp (first.act g⁻¹).toLinearMap) = second.act g (d φ)

variable [TopologicalSpace T] [IsTopologicalGroup T] [TopologicalSpace K] [CompactSpace K]
    {Δ : Subgroup T} [IsAlgClosed k] [CharP k 2]

theorem SimpleSpace.paired (H : SimpleSpace (action k j) W) (le : W ≤ functions k Δ)
    (compact : CompactClasses Δ) (cont : Continuous j)
    (p : K →* L) (onto : Function.Surjective p)
    (lim : ∀ g ∈ p.ker, Tendsto (fun n : ℕ => g ^ (2^n : ℕ)) atTop (𝓝 1))
    (θ : T ≃* T) (ct : Continuous θ) (rat : ∀ δ ∈ Δ, θ δ ∈ Δ)
    (u : K ≃* K) (comm : ∀ g, θ (j g) = j (u g))
    (w : L ≃* L) (red : ∀ g, p (u g) = w (p g))
    (f : ℕ) (conj : ∀ l, IsConj ((w l ^ (2^f : ℕ))^2) ((l⁻¹)^2)) :
    ∃ W' ≤ functions k Δ, Paired j W W' ∧
      ∀ b, b ∈ W' ↔ ∃ a ∈ W, b = fun t => a (θ t) ^ (2^f : ℕ) := by
  let F := iterateFrobeniusEquiv k 2 f
  let α := F.toRingHom
  let γ := F.symm.toRingHom
  have : RingHomInvPair α γ := RingHomInvPair.of_ringEquiv F
  have : RingHomInvPair γ α := RingHomInvPair.of_ringEquiv_symm F
  let e := twist θ α γ
  let Z := W.map e.toLinearMap
  have lz : Z ≤ functions k Δ := twist_functions θ α γ ct rat le
  have HZ : SimpleSpace (action k j) Z := H.twisted θ α γ u comm
  obtain ⟨ρ,hr⟩ := H.residual le compact cont p onto lim
  obtain ⟨σ,hs⟩ := HZ.residual lz compact cont p onto lim
  have irr := H.simple_rep ρ hr
  have := H.finite
  have := Submodule.nontrivial_iff_ne_bot.mpr H.ne
  let E := e.ofSubmodules W Z rfl
  have eq (l : L) (y : W) : E (asRep ρ (w l) y) = asRep σ l (E y) := by
    obtain ⟨g,rfl⟩ := onto l
    apply Subtype.ext
    change e (ρ (w (p g)) y).val = (σ (p g) (E y)).val
    rw [← red,hr,hs,← comm]
    exact twist_translation θ α γ _ _
  obtain ⟨d,hd⟩ := SimpleTrace.twist_dual (asRep ρ) (asRep σ) E w eq f (fun _ => rfl) conj
  refine ⟨Z,lz,⟨H,HZ,d,?_⟩,?_⟩
  · intro g φ
    have eq₁ : H.act g⁻¹ = ρ (p g)⁻¹ := by
      rw [← map_inv]
      exact LinearEquiv.ext fun y => Subtype.ext (hr g⁻¹ y).symm
    have eq₂ : HZ.act g = σ (p g) :=
      LinearEquiv.ext fun y => Subtype.ext (hs g y).symm
    rw [eq₁,eq₂]
    exact hd (p g) φ
  · intro b
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,rfl⟩

end
end ACSP.Balls
