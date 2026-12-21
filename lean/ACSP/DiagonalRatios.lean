import ACSP.DensitySign

/-!
# The powers of one inertia element

A single element with large eigenvalue ratio supplies the diagonal
family for the counting argument. The counting bound is unchanged
by the choice of basis at the place of increasing depth.
-/
namespace ACSP.TwoLines
open Matrix Filter
open scoped Matrix
noncomputable section
variable {G k Q : Type} [Group G] [Field k] {ρ : G →* GL (Fin 2) k}

def powers {w : G} {a b : kˣ}
    (eq : (ρ w).val = diagonal ![a.val,b.val]) {d : ℕ} (size : d ≤ orderOf (a/b)) :
    Family ρ (Fin d) := by
  have pw (i : Fin d) :
      (ρ (w^i.val)).val = diagonal (![a.val,b.val]^i.val) := by
    rw [map_pow,Units.val_pow_eq_pow_val,eq,diagonal_pow]
  refine ⟨fun i => w^i.val,fun i => ?_,fun i j h => ?_⟩
  · unfold fixes
    rw [pw]
    simp
  · simp only [pw,diagonal_apply_eq,Pi.pow_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := a/b) (lt_of_lt_of_le i.isLt size)
      (lt_of_lt_of_le j.isLt size)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,
      div_pow,div_pow,div_eq_div_iff (pow_ne_zero _ b.ne_zero) (pow_ne_zero _ b.ne_zero)]
    exact h

def basisChange (ρ : G →* GL (Fin 2) k) (B : GL (Fin 2) k) :=
  (MulAut.conj B).toMonoidHom.comp ρ

theorem trace_change (B : GL (Fin 2) k) (g : G) :
    (basisChange ρ B g).val.trace = (ρ g).val.trace :=
  trace_eq (isConj_iff.mpr ⟨B,rfl⟩)

variable [TopologicalSpace G] {C : Counting Q} {S : Set Q} {frob : Q → G}

theorem sign_from_inertia (k : Type) [Field k] [CharP k 2]
    (pos : C.Positive S) (ch : C.Chebotarev frob) :
    ∃ d : ℕ, ∀ (ρ : G →* GL (Fin 2) k), IsLocallyConstant ρ → Finite ρ.range →
      (∀ᶠ q in C.full, q ∈ S → (ρ (frob q)).val.trace = 0) →
      ∀ (B : GL (Fin 2) k) (w : G) (a b : kˣ),
      (basisChange ρ B w).val = diagonal ![a.val,b.val] → d ≤ orderOf (a/b) →
        ∃ ε : G →* Multiplicative (ZMod 2), Sign (basisChange ρ B) ε := by
  obtain ⟨d,hd⟩ := density_sign k pos ch
  refine ⟨d,fun ρ lc fi good B w a b eq size => ?_⟩
  let τ := basisChange ρ B
  have finite : Finite τ.range := by
    let f : ρ.range → τ.range := fun x =>
      ⟨MulAut.conj B x.val,by obtain ⟨x,g,rfl⟩ := x; exact ⟨g,rfl⟩⟩
    exact Finite.of_surjective f (fun ⟨_,g,h⟩ => ⟨ρ.rangeRestrict g,Subtype.ext h⟩)
  have traces : ∀ᶠ q in C.full, q ∈ S → (τ (frob q)).val.trace = 0 :=
    good.mono fun q h hq => (trace_change B _).trans (h hq)
  exact hd τ (lc.comp (MulAut.conj B)) traces (powers eq size) (Nat.card_fin d).ge

end
end ACSP.TwoLines
