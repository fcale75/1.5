import ACSP.ScalarNeighborhood
import ACSP.SquareClasses

/-!
# Norm conditions on an open compact level

Valuations vanish on a compact subgroup. The finitely many local
square conditions hold on a neighborhood of every element with
trivial norm at the corresponding places.
-/
namespace ACSP.ClassSet
open NumberField IsDedekindDomain TwoLines Topology Filter
noncomputable section

variable {A : Type} [Group A] [TopologicalSpace A] {V : Subgroup A}

theorem valuation_trivial (cp : IsCompact (V : Set A)) (w : A →* Multiplicative ℤ)
    (lc : IsLocallyConstant w) (x : A) (hx : x ∈ V) : w x = 1 := by
  let _ : CompactSpace V := isCompact_iff_compactSpace.mp cp
  have fin := (lc.comp_continuous (continuous_subtype_val (p := fun a => a ∈ V))).range_finite
  by_contra ne
  have nz : (w x).toAdd ≠ 0 := fun e => ne (Multiplicative.toAdd.injective e)
  have inj : Function.Injective (fun n : ℕ => w x ^ n) := by
    intro m n e
    have eq := congrArg Multiplicative.toAdd e
    dsimp only at eq
    rw [toAdd_pow,toAdd_pow,nsmul_eq_mul,nsmul_eq_mul] at eq
    exact_mod_cast mul_right_cancel₀ nz eq
  apply Set.infinite_range_of_injective inj
  apply fin.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨⟨x^n,V.pow_mem hx n⟩,map_pow w _ _⟩

omit [Group A] in
theorem open_squares {P : Type} [NontriviallyNormedField P] [CharZero P]
    [CompleteSpace P] (f : A → Pˣ) (ct : Continuous (fun a => (f a).val)) :
    IsOpen {a | IsSquare (f a)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  filter_upwards [(ct.tendsto a).eventually (LocalPower.square_near (f a).ne_zero)] with b h
  obtain ⟨u,nu,e⟩ := h
  have eq : f b = f a * Units.mk0 u nu ^ 2 := Units.ext e
  exact (show IsSquare (f b) from eq.symm ▸ (show IsSquare (f a) from ha).mul (IsSquare.sq _))

variable {N K : Type} [CommGroup N] [Field K] [NumberField K] {ν : A →* N} {δ : Kˣ →* N}
    {P : HeightOneSpectrum (𝓞 K) → Type} [∀ q, NontriviallyNormedField (P q)]
    [∀ q, CharZero (P q)] [∀ q, CompleteSpace (P q)]
    {π : ∀ q, N →* (P q)ˣ} {B : Set (HeightOneSpectrum (𝓞 K))}

structure NormPlaces (ν : A →* N) (δ : Kˣ →* N) (π : ∀ q, N →* (P q)ˣ)
    (B : Set (HeightOneSpectrum (𝓞 K))) where
  val : HeightOneSpectrum (𝓞 K) → N →* Multiplicative ℤ
  agrees : ∀ q a, val q (δ a) = q.valuationOfNeZero a
  lc : ∀ q, IsLocallyConstant ((val q).comp ν)
  ct : ∀ q ∈ B, Continuous (fun a => (π q (ν a)).val)
  finite : B.Finite
  tests : SquareTests (fun q => (π q).comp δ) B

theorem NormPlaces.neighborhood (H : NormPlaces ν δ π B)
    {V₀ : Set A} (one : ∀ a ∈ V₀, ∀ q ∈ B, π q (ν a) = 1) :
    ∃ O : Set A, IsOpen O ∧ V₀ ⊆ O ∧ ∀ V : Subgroup A, IsCompact (V : Set A) →
      (V : Set A) ⊆ O → ∃ h : IntegralNorm ν V δ π B, h.val = H.val := by
  let O := ⋂ q ∈ B, {a | IsSquare (π q (ν a))}
  refine ⟨O,H.finite.isOpen_biInter (fun q h => open_squares _ (H.ct q h)),?_,?_⟩
  · intro a ha
    apply Set.mem_iInter₂.mpr
    intro q hq
    change IsSquare (π q (ν a))
    rw [one _ ha q hq]
    exact IsSquare.one
  intro V cp sub
  exact ⟨⟨H.val,H.agrees,fun a ha q => valuation_trivial cp _ (H.lc q) a ha,H.tests,
    fun a ha q hq => Set.mem_iInter₂.mp (sub ha) q hq⟩,rfl⟩

end
end ACSP.ClassSet
