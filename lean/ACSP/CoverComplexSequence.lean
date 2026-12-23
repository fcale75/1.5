import ACSP.CoverComplexMaps
import ACSP.CechAcyclicShift

namespace ACSP.Polarization.Finiteness.CoverComplex
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] {X : Scheme.{0}} {ι : Type} [DecidableEq ι]
    (p : X ⟶ Spec (CommRingCat.of k)) (W : ι → X.Opens) {M N : X.Modules}

open CategoryTheory.Limits

variable {S : ShortComplex X.Modules} (e : S.ShortExact)

omit [DecidableEq ι] in
theorem zero (S : ShortComplex X.Modules) (x : family p W S.X₁) :
    act p W S.g (act p W S.f x) = 0 := by
  change act p W (S.f ≫ S.g) x = 0
  rw [S.zero]
  rfl

omit [DecidableEq ι] in
include e in
theorem kernel (x : family p W S.X₂) (h : act p W S.g x = 0) :
    ∃ y, act p W S.f y = x := by
  have := e.mono_f
  have ex := e.exact.map_of_mono_of_preservesKernel (Scheme.Modules.toPresheaf X)
    inferInstance inferInstance
  have lift (J : Finset ι) : ∃ t, onSections p S.f (patch W J) t = x J :=
    TopCat.Presheaf.sections_exact_of_exact (U := patch W J) ex (s := x J) (congrFun h J)
  choose y hy using lift
  exact ⟨y,funext hy⟩

omit [DecidableEq ι] in
theorem lift_faces {n : ℕ} (f : M ⟶ N)
    (sur : ∀ J : Finset ι, J.card = n → Function.Surjective (f.app (patch W J)))
    (x : family p W N) (hx : x ∈ faces p W N n) :
    ∃ y ∈ faces p W M n, act p W f y = x := by
  have aux (J : Finset ι) : ∃ y : Sections p M (patch W J),
      (J.card ≠ n → y = 0) ∧ onSections p f _ y = x J := by
    by_cases a : J.card = n
    · obtain ⟨y,eq⟩ := sur J a (x J)
      exact ⟨y,fun b => (b a).elim,eq⟩
    · exact ⟨0,fun _ => rfl,(map_zero _).trans (hx J a).symm⟩
  choose y hy eq using aux
  exact ⟨y,hy,funext eq⟩

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

omit [DecidableEq ι] in
include e in
theorem lift_positive (aff : ∀ i, IsAffineOpen (W i)) (van : affineAcyclic S.X₁)
    (n : ℕ) (x : family p W S.X₃) (hx : x ∈ faces p W S.X₃ (n+1)) :
    ∃ y ∈ faces p W S.X₂ (n+1), act p W S.g y = x := by
  apply lift_faces p W S.g _ x hx
  intro J eq
  exact onto_affine e van _ (patch_affine W aff (Finset.card_pos.mp (by omega)))

end
end ACSP.Polarization.Finiteness.CoverComplex
