import ACSP.CurvePullbackRigidity
import ACSP.CurveFinitePullback

/-! # Polynomial section data for Theorem A

The only maps requested are linear maps with the prescribed inverse
images of zero sets. Neither their normalization nor compatibility
between different choices of these maps is assumed.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {p n : ℕ}

def Lifts (k : Type) [Field k] (n : ℕ) : Prop :=
  ∀ u : Points k, n • u = 0 → ∃ f : Space k n →ₗ[k] Space k n,
    ∀ z P, vanishes (f z) P ↔ vanishes z (P+u)

theorem Lifts.equiv (h : Lifts k n) (pos : 0 < n) (u : Points k) :
    ∃ f : Space k n ≃ₗ[k] Space k n, n • u = 0 → Moves u f := by
  by_cases hu : n • u = 0
  · obtain ⟨f,hf⟩ := h u hu
    have := finite k n
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro z hz
      apply determined ∅
      intro x _ y hy
      let P := Affine.Point.some x y hy
      have v := (hf z (P-u)).mp (by rw [hz]; exact zero_vanishes pos _)
      rw [sub_add_cancel] at v
      exact (show read z x y = 0 from v).trans
        (show read (0 : Space k n) x y = 0 from zero_vanishes pos P).symm
    exact ⟨LinearEquiv.ofBijective f ⟨inj,LinearMap.surjective_of_injective inj⟩,fun _ => hf⟩
  exact ⟨LinearEquiv.refl _ _,fun hn => (hu hn).elim⟩

def Lifts.level (h : Lifts k n) (pos : 0 < n) : Translations k (Space k n) n :=
  translations n (fun u => (h.equiv pos u).choose) (fun u => (h.equiv pos u).choose_spec)

theorem Lifts.moves (h : Lifts k n) (pos : 0 < n) {u : Points k} (hu : n • u = 0) :
    Moves u ((h.level pos).op u) :=
  (h.equiv pos u).choose_spec hu

def Pulls (k : Type) [Field k] (p n : ℕ) : Prop :=
  ∃ g : Space k (p^n) →ₗ[k] Space k (p^(n+2)), Along p g

def sections (odd : Odd p) (lift : ∀ n : ℕ, Lifts k (p^n)) (pull : ∀ n : ℕ, Pulls k p n) :
    CurveSections k p where
  V n := Space k (p^n)
  level n := (lift n).level (pow_pos odd.pos n)
  finite := finite _ _
  zeros := zeroData _ (pow_pos odd.pos 1) (fun _ hx z _ =>
    (lift 1).moves (pow_pos odd.pos _) hx z)
  power _ z := power z p
  homogeneous _ c z := homogeneous z p c
  power_ne n := ⟨_,power_ne (one_ne k (p^n)) p⟩
  tensor n _ hx := tensor ((lift n).moves (pow_pos odd.pos _) hx)
    ((lift (n+1)).moves (pow_pos odd.pos _) (CurveSections.up hx)) odd.pos
  pull n := (pull n).choose
  pull_ne n := ⟨_,(pull n).choose_spec.nonzero odd (pow_pos odd.pos _) (pow_pos odd.pos _)⟩
  pullback n _ hx := (pull n).choose_spec.equivariant odd (pow_pos odd.pos _) (pow_add p n 2)
    ((lift n).moves (pow_pos odd.pos _) (CurveSections.down hx))
    ((lift (n+2)).moves (pow_pos odd.pos _) (CurveSections.up hx))

end
end ACSP.Inversion.HamiltonCurve.Pole
