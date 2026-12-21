import ACSP.CompactKernel

/-!
# The comparison on translates of vectors of depth zero

The original vector can be fixed at a shallower level than t.
For each translate we only need a single element of the corresponding
conjugate subgroup on which the character has the prescribed value.
-/
namespace ACSP.Sp.Line
open Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type} [Field P] [Field k] {O : Subring P} {ψ : P → kˣ} {a b q s : P}

open Hecke ClassSet DoubleCoset

def atLattice (O : Subring P) (t : ℕ) (L : GL (Fin 2) P) (h : SL P) : Prop :=
  ∃ M ∈ integralRing O, L.inv * h.val * L.val = 1 + (t:P) • M

def meets (O : Subring P) (ψ : P → kˣ) (a b q s : P) (t : ℕ) (v : k) : Prop :=
  ∀ L : GL (Fin 2) P, ∃ h : SL P, atLattice O t L h ∧
    Value ψ (integralRing O) q s (dual a b) h v

variable {A K : Type} [Group A] [Field K] [TopologicalSpace A] {t : ℕ} {v : k}

def depthZero (O : Subring P) (t : ℕ) (j : SL P →* A) (K : Type) [Field K] :
    Submodule K (A → K) :=
  Submodule.span K {f | IsLocallyConstant f ∧ ∃ L, ∀ h : SL P, atLattice O t L h →
    ∀ z, f (z * j h) = f z}

variable [TopologicalSpace P] [IsTopologicalGroup A]
    {j : SL P →* A} {u : SL P}

omit [TopologicalSpace P] in
theorem depthZero_translate (B : GL (Fin 2) P →* A)
    (eq : ∀ h, B (SpecialLinearGroup.toGL h) = j h) (L : GL (Fin 2) P)
    {f : A → K} (lc : IsLocallyConstant f)
    (fix : ∀ g : GL (Fin 2) P, (∃ M ∈ integralRing O, g.val = 1 + (t:P) • M) →
      ∀ z, f (z * B g) = f z) :
    (fun z => f (z * B L)) ∈ depthZero O t j K := by
  refine Submodule.subset_span ⟨lc.comp_continuous (continuous_id.mul continuous_const),L,?_⟩
  intro h hh z
  have e := fix (L⁻¹ * SpecialLinearGroup.toGL h * L) hh (z * B L)
  rw [map_mul,map_mul,map_inv,eq,← mul_assoc,← mul_assoc,mul_inv_cancel_right] at e
  exact e

theorem Level.compare (D : Level O ψ a b q s) (test : meets O ψ a b q s t v)
    (nv : v ≠ 0) (hu : Value ψ (integralRing O) q s (dual a b) u v) (cj : Continuous j)
    (z : A) {f : A → K} (hf : f ∈ depthZero O t j K) :
    compareCosets K (fun x : D.kernel => z * j x.val * j u)
      (fun x => z * j x.val) f ∈ differences D.kernel K := by
  refine (show depthZero O t j K ≤ (differences D.kernel K).comap
    (compareCosets K (fun x : D.kernel => z * j x.val * j u) (fun x => z * j x.val)) from ?_) hf
  apply Submodule.span_le.mpr
  rintro F ⟨lc,L,fix⟩
  obtain ⟨h,hh,val⟩ := test L
  have mem : u * h⁻¹ ∈ D.kernel := by
    simpa only [mul_inv_cancel₀ nv] using! D.mul hu (D.inv val)
  apply difference_of_shift _ _ (lc.comp_continuous
    (continuous_const.mul (cj.comp continuous_subtype_val))) (⟨_,mem⟩ : D.kernel)
  intro x
  change F (z * j x.val * j u) = F (z * j (x.val * (u * h⁻¹)))
  rw [← fix h hh (z * j (x.val * (u * h⁻¹))),mul_assoc,← map_mul,mul_assoc,
    ← map_mul,mul_assoc,inv_mul_cancel_right]

theorem Level.comparison (D : Level O ψ a b q s) (test : meets O ψ a b q s t v)
    (nv : v ≠ 0) (hu : Value ψ (integralRing O) q s (dual a b) u v) (cj : Continuous j)
    (z : A) {Γ U : Subgroup A} {f : Classes Γ U → K}
    (hf : (f ∘ DoubleCoset.mk Γ U) ∈ depthZero O t j K) :
    ClassSet.comparison Γ U (fun x : D.kernel => z * j x.val) (j u) K f ∈
      differences D.kernel K :=
  D.compare test nv hu cj z hf

end
end ACSP.Sp.Line
