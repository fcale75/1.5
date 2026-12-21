import ACSP.ProductPeriods
import ACSP.NormPlaces

/-!
# Extension at a level with trivial central character

The family specifies the allowed levels before adjoining the
center. Its members can shrink to the compact product with trivial
components at the remaining bad places. We require the local
description only for this limiting product.
-/
namespace ACSP.Balls
open ClassSet NumberField IsDedekindDomain
noncomputable section

variable {F A T N : Type} [Field F] [NumberField F] [Group A] [Group T] [CommGroup N]
    [TopologicalSpace T] [IsTopologicalGroup T] [TopologicalSpace A] [IsTopologicalGroup A]
    {ν : A →* N} {Γ : Subgroup A} {Δ : Subgroup T} {e : T →* A}
    {δ : Fˣ →* N} {s : N →* A}
    {P : HeightOneSpectrum (𝓞 F) → Type} [∀ q, NontriviallyNormedField (P q)]
    [∀ q, CharZero (P q)] [∀ q, CompleteSpace (P q)]
    {π : ∀ q, N →* (P q)ˣ} {B : Set (HeightOneSpectrum (𝓞 F))}
    {k K J : Type} [Field k] [Group K] {j : K →* T}
    {R : Subgroup T} {v : J → OddPlace T k Δ} {m : J → ℕ}
    {W Z : Submodule k (T → k)} {z : T → k} {family : Set (Subgroup A)}

structure LimitingLevel (C : NormKernel ν Γ Δ e) (π : ∀ q, N →* (P q)ˣ)
    (B : Set (HeightOneSpectrum (𝓞 F))) (family : Set (Subgroup A))
    (j : K →* T) (R : Subgroup T) (v : J → OddPlace T k Δ) (m : J → ℕ)
    (W Z : Submodule k (T → k)) where
  V₀ : Set A
  compact : IsCompact V₀
  one : ∀ a ∈ V₀, ∀ q ∈ B, π q (ν a) = 1
  parts : ∀ t : T, ∀ c ∈ C.K, ∀ a ∈ V₀, c*a = e t →
    t ∈ (Subgroup.closure (factors j R v m W Z)).topologicalClosure
  shrink : ∀ O : Set A, IsOpen O → V₀ ⊆ O →
    ∃ V ∈ family, IsCompact (V : Set A) ∧ IsOpen (V : Set A) ∧ (V : Set A) ⊆ O

theorem Prescribed.level (h : Prescribed j Δ R v m W Z z)
    (C : NormKernel ν Γ Δ e) (sc : Scalars ν Γ δ s) (H : NormPlaces ν δ π B)
    (closed : IsClosed (ν.ker : Set A))
    (bounded : ∀ x, (∀ q, H.val q x = 1) → s x ∈ C.K)
    (units : ∀ l x, (v l).red x ≠ 0 → IsUnit x)
    (zero : ∀ l, (v l).red ⟨_,(v l).int⟩ = 0) (odd : ∀ l, (2:(v l).F) ≠ 0)
    (sign : ∀ l, (v l).i (minusId _) ∈ j.range)
    (L : LimitingLevel C π B family j R v m W Z) :
    ∃ V ∈ family, ∃ U : Subgroup A, U = withScalars s V ∧ IsOpen (U : Set A) ∧
      Level e ν Γ U U Δ (U.comap e) ∧ U.comap e ≤ periods z := by
  have fix := h.invariance C.classes units zero odd sign
  have op := C.classes.open_periods h.1.1 h.1.2
  obtain ⟨O,o,inside,period⟩ := C.shrink closed op L.compact
    (fun t c hc a ha eq => fix (L.parts t c hc a ha eq))
  obtain ⟨O',o',inside',norm⟩ := H.neighborhood L.one
  obtain ⟨V,hV,cp,ov,sub⟩ := L.shrink _ (o.inter o') (Set.subset_inter inside inside')
  obtain ⟨I,hI⟩ := norm V cp (Set.Subset.trans sub Set.inter_subset_right)
  refine ⟨V,hV,withScalars s V,rfl,Subgroup.isOpen_mono le_sup_right ov,I.level sc C,?_⟩
  exact I.period C sc (by rw [hI]; exact bounded)
    (fun t c hc a ha eq => period t c hc a (sub ha).1 eq)

omit [IsTopologicalGroup T] [TopologicalSpace A] [IsTopologicalGroup A] in
theorem Prescribed.extension (h : Prescribed j Δ R v m W Z z)
    {U : Subgroup A} (level : Level e ν Γ U U Δ (U.comap e))
    (fix : U.comap e ≤ periods z) (central : s.range ≤ U) :
    ∃ f : A → k, Extends e Γ U z f ∧ f 1 ≠ 0 ∧ ∀ a x, f (a*s x) = f a := by
  obtain ⟨f,hf⟩ := ClassSet.extend level z h.1.2 (fun w hw => fix hw)
  refine ⟨f,hf,?_,fun a x => ?_⟩
  · simpa using (hf.restrict 1).trans_ne h.2.1
  simpa using hf.invariant Γ.one_mem (central (show s x ∈ s.range from ⟨x,rfl⟩)) a

end
end ACSP.Balls
