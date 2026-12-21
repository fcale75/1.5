import ACSP.ImageDensity

/-!
# The quadratic character on the original Galois group

Pass to the finite residual image only for the counting argument.
Pull the resulting sign back to the original group. The lower
bound on the number of diagonal ratios is uniform in the depth.
-/
namespace ACSP.TwoLines
open Matrix Filter
open scoped Matrix
noncomputable section
variable {G k Q I : Type} [Group G] [Field k] {ρ : G →* GL (Fin 2) k}

theorem trace_eq {a b : GL (Fin 2) k} (h : IsConj a b) : b.val.trace = a.val.trace := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp h
  rw [Units.val_mul,trace_mul_comm,Units.val_mul,← Matrix.mul_assoc,
      ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul]

def Family.image (D : Family ρ I) : Family ρ.range.subtype I where
  t i := ρ.rangeRestrict (D.t i)
  diag := D.diag
  sep := D.sep

variable [TopologicalSpace G] {C : Counting Q} {S : Set Q} {frob : Q → G}

structure Sign (ρ : G →* GL (Fin 2) k) (ε : G →* Multiplicative (ZMod 2)) : Prop where
  onto : Function.Surjective ε
  lc : IsLocallyConstant ε
  diag : ∀ g, ε g = 1 ↔ fixes ρ g
  anti : ∀ g, ε g ≠ 1 ↔ swaps ρ g

theorem density_sign (k : Type) [Field k] [CharP k 2]
    (pos : C.Positive S) (ch : C.Chebotarev frob) :
    ∃ d : ℕ, ∀ (ρ : G →* GL (Fin 2) k) [Finite ρ.range], IsLocallyConstant ρ →
      (∀ᶠ q in C.full, q ∈ S → (ρ (frob q)).val.trace = 0) →
      ∀ {I : Type}, Family ρ I → d ≤ Nat.card I →
        ∃ ε : G →* Multiplicative (ZMod 2), Sign ρ ε := by
  obtain ⟨d,large⟩ := pos.uniform ch
  refine ⟨d,fun ρ _ lc traces {I} D size => ?_⟩
  have sm : IsLocallyConstant ρ.rangeRestrict := by
    rw [IsLocallyConstant.iff_eventually_eq] at lc ⊢
    intro g
    filter_upwards [lc g] with h e
    exact Subtype.ext e
  let B : Set ρ.range := {g | g.val.val.trace = 0}
  have conj (x y : ρ.range) (h : IsConj x y) (hx : x ∈ B) : y ∈ B :=
    (trace_eq (ρ.range.subtype.map_isConj h)).trans hx
  have many : 2 * Nat.card ρ.range < Nat.card I * Nat.card (Z ρ.range.subtype) :=
    (large ρ.rangeRestrict ρ.rangeRestrict_surjective sm B conj traces).trans_le
      (Nat.mul_le_mul_right _ size)
  obtain ⟨ε,onto,diag,anti⟩ := quadratic_character D.image many
  exact ⟨ε.comp ρ.rangeRestrict,onto.comp ρ.rangeRestrict_surjective,
    sm.comp ε,fun g => diag _,fun g => anti _⟩

end
end ACSP.TwoLines
