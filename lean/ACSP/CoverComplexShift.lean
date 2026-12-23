import ACSP.CoverComplexSequence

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

variable [CharP k 2]

include e in
theorem derivative (n : ℕ) (x : family p W S.X₂) (hx : x ∈ faces p W S.X₂ n)
    (h : act p W S.g x ∈ cycles p W S.X₃ n) :
    diff p W S.X₂ x ∈ (cycles p W S.X₁ (n+1)).map (act p W S.f) := by
  have := e.mono_f
  obtain ⟨y,eq⟩ := kernel p W e (diff p W S.X₂ x) (by rw [← commute]; exact h.2)
  refine ⟨y,⟨reflect p W S.f (by rw [eq]; exact diff_faces p W S.X₂ n hx),?_⟩,eq⟩
  change diff p W _ y = 0
  apply act_inj p W S.f
  rw [← commute,eq,square,map_zero]

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

include e in
theorem shift (aff : ∀ i, IsAffineOpen (W i)) (van : affineAcyclic S.X₁)
    (n : ℕ) (small : finite p W S.X₁ (n+1)) :
    FiniteModulo (cycles p W S.X₃ (n+1)) ((cycles p W S.X₂ (n+1)).map (act p W S.g)) := by
  let a := act p W S.f
  let b := act p W S.g
  let d := diff p W S.X₂
  let Z := faces p W S.X₂ (n+1) ⊓ (cycles p W S.X₃ (n+1)).comap b
  let B := (faces p W S.X₁ (n+1)).map a
  have sub : B ≤ Z := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨act_faces p W S.f hx,show act p W S.g (act p W S.f x) ∈ cycles p W S.X₃ (n+1) by
      rw [zero];exact Submodule.zero_mem _⟩
  unfold finite at small
  rw [ite_eq_right (Nat.succ_ne_zero n)] at small
  have g : FiniteModulo (Z.map d) (B.map d) := by
    apply (small.map a).mono
    · rintro _ ⟨x,hx,rfl⟩
      exact derivative p W e _ x hx.1 hx.2
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,commute p W S.f x⟩
  apply ((g.lift sub).map b).mono
  · intro x hx
    obtain ⟨y,hy,eq⟩ := lift_positive p W e aff van n x hx.1
    exact ⟨y,⟨hy,show act p W S.g y ∈ cycles p W S.X₃ (n+1) by rw [eq];exact hx⟩,eq⟩
  · rw [Submodule.map_sup]
    apply sup_le
    · rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
      have eq : b (a x) = 0 := zero p W S x
      rw [eq]
      exact Submodule.zero_mem _
    exact Submodule.map_mono (inf_le_inf inf_le_left le_rfl)

end
end ACSP.Polarization.Finiteness.CoverComplex
