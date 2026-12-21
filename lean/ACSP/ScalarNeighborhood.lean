import ACSP.ScalarLevel

/-!
# Shrinking only at the other bad places

Fix an initial compact subgroup V₀ with trivial components at
the places where the level may shrink. Allow all scalar units
at once. Compactness gives one neighborhood of V₀ that works
for all these units. This also applies at places over two,
without a congruence assertion about square roots there.
-/
namespace ACSP.ClassSet
open NumberField IsDedekindDomain Topology
noncomputable section

variable {A T N k : Type} [Group A] [Group T] [CommGroup N]
    [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace T]
    {ν : A →* N} {Γ V : Subgroup A} {Δ : Subgroup T} {e : T →* A}
    {z : T → k} (C : NormKernel ν Γ Δ e)

theorem NormKernel.shrink (closed : IsClosed (ν.ker : Set A))
    (op : IsOpen (periods z : Set T)) {V₀ : Set A} (compact : IsCompact V₀)
    (fixed : ∀ t : T, ∀ c ∈ C.K, ∀ v ∈ V₀, c * v = e t → t ∈ periods z) :
    ∃ O : Set A, IsOpen O ∧ V₀ ⊆ O ∧
      ∀ t : T, ∀ c ∈ C.K, ∀ v ∈ O, c * v = e t → t ∈ periods z := by
  obtain ⟨U,ou,eq⟩ := C.emb.isInducing.isOpen_iff.mp op
  have mem (t : T) : e t ∈ U ↔ t ∈ periods z := by
    change t ∈ e ⁻¹' U ↔ _
    rw [eq]
    rfl
  have ck : IsCompact (C.K : Set A) := isCompact_iff_compactSpace.mpr C.compact
  let X := (fun p : A × A => p.1*p.2) ⁻¹' ((ν.ker : Set A)ᶜ ∪ U)
  have openX : IsOpen X := (closed.isOpen_compl.union ou).preimage continuous_mul
  have sub : (C.K : Set A) ×ˢ V₀ ⊆ X := by
    rintro ⟨c,v⟩ ⟨hc,hv⟩
    by_cases h : c*v ∈ ν.ker
    · obtain ⟨t,ht⟩ := (show c*v ∈ e.range by rw [C.kernel]; exact h)
      exact Or.inr (show c*v ∈ U from ht ▸ (mem t).mpr (fixed t c hc v hv ht.symm))
    exact Or.inl h
  obtain ⟨_,O,_,oo,l,r,sub'⟩ := generalized_tube_lemma ck compact openX sub
  refine ⟨O,oo,r,?_⟩
  intro t c hc v hv he
  have hit : c*v ∈ (ν.ker : Set A)ᶜ ∪ U := sub' (show (c,v) ∈ _ from ⟨l hc,hv⟩)
  rw [he] at hit
  exact (mem t).mp (hit.resolve_left fun h => h (C.kernel ▸ (show e t ∈ e.range from ⟨t,rfl⟩)))

variable {K : Type} [Field K] [NumberField K] {δ : Kˣ →* N} {s : N →* A}
    {M : HeightOneSpectrum (𝓞 K) → Type} [∀ q, CommGroup (M q)]
    {π : ∀ q, N →* M q} {B : Set (HeightOneSpectrum (𝓞 K))}

omit [IsTopologicalGroup A] in
theorem IntegralNorm.period (H : IntegralNorm ν V δ π B) (Z : Scalars ν Γ δ s)
    (bounded : ∀ x, (∀ q, H.val q x = 1) → s x ∈ C.K)
    (fixed : ∀ t : T, ∀ c ∈ C.K, ∀ v ∈ V, c * v = e t → t ∈ periods z) :
    (withScalars s V).comap e ≤ periods z := by
  intro t ht
  obtain ⟨x,v,hv,eq⟩ := (Z.mem (e t)).mp ht
  apply fixed t _ (bounded x ?_) _ hv eq
  intro q
  have norm : ν (s x * v) = 1 := by
    rw [eq]
    exact MonoidHom.mem_ker.mp (C.kernel ▸ (show e t ∈ e.range from ⟨t,rfl⟩))
  have h := congrArg (H.val q) norm
  rw [map_mul,Z.square,map_mul,H.units _ hv,mul_one,map_pow,pow_two,map_one] at h
  have h' : (H.val q x).toAdd + (H.val q x).toAdd = 0 := congrArg Multiplicative.toAdd h
  exact Multiplicative.toAdd.injective (show (H.val q x).toAdd = 0 by omega)

end
end ACSP.ClassSet
