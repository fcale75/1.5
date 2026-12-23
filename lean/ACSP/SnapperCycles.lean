import ACSP.SnapperDirectSum
import ACSP.SnapperLocalExact
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

theorem cycle_short (a : M ⟶ N) (b : N ⟶ L) (z : a ≫ b = 0)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W ≤ V, Function.Exact (a.app W) (b.app W)) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      S.X₁ = kernel a ∧ S.X₂ = M ∧ S.X₃ = kernel b := by
  let g := kernel.lift b a z
  have fac : g ≫ kernel.ι b = a := kernel.lift_ι _ _ _
  have zg : kernel.ι a ≫ g = 0 := by
    rw [← cancel_mono (kernel.ι b),Category.assoc,fac,kernel.condition,zero_comp]
  let S := ShortComplex.mk _ _ zg
  let u : S ⟶ ShortComplex.kernelSequence a :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι b
      comm₁₂ := (Category.id_comp (kernel.ι a)).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp a).trans fac.symm }
  have : Epi u.τ₁ := inferInstanceAs (Epi (𝟙 (kernel a)))
  have : IsIso u.τ₂ := inferInstanceAs (IsIso (𝟙 M))
  have : Mono u.τ₃ := inferInstanceAs (Mono (kernel.ι b))
  refine ⟨S,?_,rfl,rfl,rfl⟩
  exact {
    exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono u).mpr
      (ShortComplex.kernelSequence_exact a)
    mono_f := inferInstanceAs (Mono (kernel.ι a))
    epi_g := onto_kernel a b z h }

structure Row (X : Scheme.{0}) where
  M : ℕ → X.Modules
  d : ∀ i, M (i+1) ⟶ M i
  zero : IsZero (M 0)
  comp : ∀ i, d (i+1) ≫ d i = 0

def Row.exactOn (C : Row X) (V : X.Opens) : Prop :=
  ∀ i, Function.Exact ((C.d (i+1)).app V) ((C.d i).app V)

def Row.locallyExact (C : Row X) : Prop :=
  ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ∀ W ≤ V, C.exactOn W

variable (C : Row X) {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (d : ℕ)

theorem Row.step (h : C.locallyExact) (i : ℕ) (a : bounded p d (kernel (C.d (i+1))))
    (b : bounded p d (C.M (i+2))) :
    bounded p d (kernel (C.d i)) ∧ coherentEuler p d (C.M (i+2)) =
      coherentEuler p d (kernel (C.d (i+1))) + coherentEuler p d (kernel (C.d i)) := by
  obtain ⟨S,ex,l,m,r⟩ := cycle_short _ _ (C.comp i) (by
    intro x
    obtain ⟨V,hx,hV⟩ := h x
    exact ⟨V,hx,fun W hw => hV W hw i⟩)
  rw [← l] at a
  rw [← m] at b
  rw [← l,← m,← r]
  exact ⟨bounded.quotient ex a b,(additive ex a b).symm⟩

end
end ACSP.Polarization.Snapper
