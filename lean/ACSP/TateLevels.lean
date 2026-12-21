import ACSP.TateImage
import ACSP.PairLattices

/-! # Integral copies on a pair in the two Tate lattices -/
namespace ACSP.Arithmetic.Dihedral.Tate
open Sp RankOne Matrix Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I]

def pair (x y : ℤ_[p]) : Fin 2 → ℚ_[p] := ![(x : ℚ_[p]),(y : ℚ_[p])]

def diag (r : ℤ_[p]) (hr : (r : ℚ_[p]) ≠ 0) : Fin 2 → ℚ_[p]ˣ :=
  ![1,Units.mk0 _ hr]

theorem diag_eval (r : ℤ_[p]) (hr : (r : ℚ_[p]) ≠ 0) (v : Fin 2 → ℤ_[p]) :
    (gramMatrix (diag r hr)).val *ᵥ (fun i => (v i : ℚ_[p])) = pair (v 0) (r * v 1) := by
  change (Matrix.diagonal _) *ᵥ _ = _
  ext j
  rw [Matrix.mulVec_diagonal]
  fin_cases j <;> simp [diag,pair]

theorem diag_vectors (r : ℤ_[p]) (hr : (r : ℚ_[p]) ≠ 0) (z : Fin 2 → ℚ_[p]) :
    z ∈ vectors (diag r hr) ↔ ∃ s t : ℤ_[p], r ∣ t ∧ pair s t = z := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v 0,r * v 1,dvd_mul_right _ _,(diag_eval r hr v).symm⟩
  · rintro ⟨s,t,⟨u,rfl⟩,rfl⟩
    exact ⟨![s,u],diag_eval r hr ![s,u]⟩

variable {A : Type} [Group A] [TopologicalSpace A]
    (ι : Group₂ ℚ_[p] →* A) (i : I)

def Preserves (L : Submodule ℤ_[p] (Vec I ℤ_[p])) (g : Group₂ ℚ_[p]) : Prop :=
  ∀ x ∈ L, ∃ s t : ℤ_[p], insertPair i x s t ∈ L ∧
    pair s t = g.val *ᵥ pair (x (.inl i)) (x (.inr i))

def Level (L : Submodule ℤ_[p] (Vec I ℤ_[p])) (P : OpenSubgroup A) : Prop :=
  ∀ g, Preserves i L g → Preserves i L g⁻¹ → ι g ∈ P

variable {ι i} {P Q : OpenSubgroup A} {L : Submodule ℤ_[p] (Vec I ℤ_[p])}

theorem Level.admits (lev : Level ι i L P) (r : ℤ_[p]) (hr : (r : ℚ_[p]) ≠ 0)
    (div : ∀ x ∈ L, r ∣ x (.inr i))
    (ins : ∀ x ∈ L, ∀ s t, r ∣ t → insertPair i x s t ∈ L) :
    Admits ι (diag r hr) P := by
  have preserves (g : Group₂ ℚ_[p])
      (maps : ∀ v ∈ vectors (diag r hr), g.val *ᵥ v ∈ vectors (diag r hr)) :
      Preserves i L g := by
    intro x hx
    obtain ⟨s,t,dt,e⟩ := (diag_vectors r hr _).mp
      (maps _ ((diag_vectors r hr _).mpr ⟨_,_,div x hx,rfl⟩))
    exact ⟨s,t,ins x hx s t dt,e⟩
  intro g hg
  apply lev g (preserves g (fun v => (hg v).mpr))
  apply preserves
  intro v hv
  apply (hg _).mp
  rwa [mulVec_mulVec,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
    SpecialLinearGroup.coe_one,one_mulVec]

variable [Fintype I] {b : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)} (T : Isogeny b)

def Isogeny.commonTorus (h : Aligned b i) (std : Level ι i ⊤ P)
    (image : Level ι i T.B.range Q) : CommonTorus p P Q :=
  common ι _ _
    (std.admits 1 (by simp) (fun _ _ => one_dvd _) (fun _ _ _ _ _ => Submodule.mem_top))
    (image.admits p (by rw [PadicInt.coe_natCast]; exact Picard.padic_nz p)
      (fun _ hx => T.second h hx) (fun _ hx => T.replace h hx))

theorem Isogeny.diagonal (h : Aligned b i) (std : Level ι i ⊤ P)
    (image : Level ι i T.B.range Q) (u : ℤ_[p]ˣ) :
    ((T.commonTorus h std image).second (torus u)).val =
      ι (SpecialLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) (torus u)) := by
  unfold Isogeny.commonTorus common
  simp only [MonoidHom.codRestrict_apply,MonoidHom.comp_apply,torus_copy]

end
end ACSP.Arithmetic.Dihedral.Tate
