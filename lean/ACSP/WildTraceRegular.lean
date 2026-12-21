import ACSP.WildTraceTorus
import ACSP.PicardInertia

/-! # Regularity and vanishing on every root from wild traces

The Weyl group acts by permuting three coordinates at each place. Its
stabilizer is trivial already on wild inertia. This also proves regularity
of every torus character with the prescribed reciprocity on wild inertia. -/
namespace ACSP.Picard.Sim
open LocalInertia
noncomputable section
variable {t : ℕ} [Fact t.Prime] {k I : Type} [Field k]
local notation "W" => weil t

structure WeilRegular (r : (W) →* Torus k I) : Prop where
  smooth : IsLocallyConstant r
  semisimple : semisimpleParameter (diag.comp r)
  ramified : ∃ w : W, w.val.2 = 1 ∧ diag (r w) ≠ 1
  weyl : ∀ i, ∀ σ : Equiv.Perm (Fin 3),
    (∀ j, constituent r i (σ j) = constituent r i j) → σ = 1
  regular : ∀ η : Torus ℚ_[t] I →* kˣ,
    (∀ i j, ∀ w ∈ weilWild t, constituent r i j w = η (diagonalUnit i j (artin t w))) →
    RegularCharacter η
  generic : ∀ α, DualRoot α → Wild.Acyclic (α.comp r)

variable [Nonempty I]

theorem regular_of_separation (nt : (t:k) ≠ 0) (r : (W) →* Torus k I)
    (lc : IsLocallyConstant r)
    (sep : ∀ i, ∃ w ∈ weilWild t, Function.Injective ((r w).2 i)) : WeilRegular r := by
  let _ : (weilWild t).Normal := weil_normal
  let _ : CompactSpace (weilWild t) := weil_compact
  have distinct (i : I) (a b : Fin 3) (ne : a ≠ b) :
      ∃ w ∈ weilWild t, constituent r i a w ≠ constituent r i b w := by
    obtain ⟨w,hw,h⟩ := sep i
    exact ⟨w,hw,fun e => ne (h e)⟩
  refine ⟨lc,?_,?_,?_,fun _ h => regular_of_wild h distinct,?_⟩
  · intro i U _
    obtain ⟨V,h,c⟩ := diagonal_complement U
    exact ⟨V,h,fun w => c (fun j => ((r w).2 i j).val)⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨w,hw,h⟩ := distinct i 0 1 (by decide)
    refine ⟨w,hw.2,fun e => h ?_⟩
    have eq : r w = 1 := diagonal_injective (e.trans (map_one diag).symm)
    change (r w).2 i 0 = (r w).2 i 1
    rw [eq]
    rfl
  · intro i σ h
    apply Equiv.ext
    intro j
    by_contra ne
    obtain ⟨w,_,diff⟩ := distinct i (σ j) j ne
    exact diff (DFunLike.congr_fun (h j) w)
  intro α root
  obtain ⟨i,a,b,ne,rfl⟩ := dualRoot_ratio root
  obtain ⟨w,hw,h⟩ := distinct i a b ne
  refine Wild.acyclic (N := weilWild t) ?_ (lc.comp (ratio i a b))
    ⟨w,hw,fun e => h (div_eq_one.mp e)⟩
  intro U
  obtain ⟨n,hU⟩ := weil_powers U
  rw [Subgroup.index_eq_card] at hU
  rw [hU,Nat.cast_pow]
  exact pow_ne_zero _ nt

theorem regular_of_traces (nt : (t:k) ≠ 0) (φ : (W) →* GroupAt k I)
    (ψ : (W) →* Torus k I) (sm : IsLocallyConstant φ) (lc : IsLocallyConstant ψ)
    (tr : WildTraces φ ψ)
    (sep : ∀ i, ∃ w ∈ weilWild t, Function.Injective ((ψ w).2 i)) :
    ∃ (B : I → Matrix.GeneralLinearGroup (Fin 3) k) (r : (W) →* Torus k I),
      diag.comp r = changeBasis B φ ∧ WeilRegular r := by
  obtain ⟨B,r,eq,hw⟩ := wild_torus nt φ ψ sm lc tr sep
  refine ⟨B,r,eq,regular_of_separation nt r ?_ ?_⟩
  · have h : IsLocallyConstant (diag.comp r) := by
      rw [eq]
      exact sm.comp (MulAut.conj ((1,B) : GroupAt k I)⁻¹)
    rw [IsLocallyConstant.iff_eventually_eq] at h ⊢
    intro x
    filter_upwards [h x] with y hy
    exact diagonal_injective hy
  · intro i
    obtain ⟨w,m,h⟩ := sep i
    exact ⟨w,m,by rw [hw w m]; exact h⟩

end
end ACSP.Picard.Sim
