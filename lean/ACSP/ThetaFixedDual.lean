import ACSP.ThetaOrbit

/-! A lattice fixes a unique functional with prescribed value on the
basic vector. This also holds for an infinite orbit. -/
namespace ACSP.Theta
open Module
noncomputable section
variable {M k Y : Type} [AddCommGroup M] [Field k] [AddCommGroup Y] [Module k Y]
    {W : M → Y ≃ₗ[k] Y} {a : M → M → kˣ} {L : Set M} {φ : Y}

theorem weight_zero (w : Law a W) (h : Fixed L W φ) (nz : φ ≠ 0) (l : L) :
    weight a L 0 l = 1 := by
  apply (smul_left_inj nz).mp
  simpa only [w.zero, h _ l.property, one_smul] using (eigen w h 0 l).symm

theorem fixed_dual (w : Law a W) (sep : Separates a L)
    (h : Fixed L W φ) (nz : φ ≠ 0) (cy : Cyclic W φ) :
    ∃ F : Y →ₗ[k] k, F φ = 1 ∧ ∀ l ∈ L, ∀ y, F (W l y) = F y := by
  classical
  let Ξ := Set.range (weight a L)
  let r : Ξ → M := fun i => i.property.choose
  have rep (i : Ξ) : weight a L (r i) = i.val := i.property.choose_spec
  have inj : Function.Injective (fun i => weight a L (r i)) := by
    intro i j e
    exact Subtype.ext ((rep i).symm.trans (e.trans (rep j)))
  have diff (n : M) : r (Set.rangeFactorization (weight a L) n) - n ∈ L :=
    sep _ _ (rep _)
  have sp : ⊤ ≤ Submodule.span k (Set.range fun i => W (r i) φ) := by
    rw [← show Submodule.span k (Set.range fun m => W m φ) = ⊤ from cy]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    dsimp only
    rw [proportional w h (diff n)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  let B := Basis.mk (independent w h nz r inj) sp
  let i₀ : Ξ := Set.rangeFactorization (weight a L) 0
  let F := B.coord i₀
  have hr : r i₀ ∈ L := by simpa only [sub_zero] using diff 0
  have hf (i : Ξ) : F (W (r i) φ) = if i = i₀ then 1 else 0 := by
    have eb : B i = W (r i) φ := by simp only [B,Basis.mk_apply]
    rw [← eb]
    simp [F,Finsupp.single_apply]
  refine ⟨F, ?_, fun l hl => ?_⟩
  · simpa [h _ hr] using hf i₀
  have eq : F.comp (W l).toLinearMap = F := by
    apply B.ext
    intro i
    simp only [B, Basis.mk_apply,LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [eigen w h _ ⟨l,hl⟩,map_smul,hf]
    split
    · next e => subst i
                have er : weight a L (r i₀) = weight a L 0 := rep _
                rw [er,weight_zero w h nz,one_smul]
    · rw [smul_zero]
  exact LinearMap.congr_fun eq

theorem fixed_dual_ext (w : Law a W) (sep : Separates a L)
    (h : Fixed L W φ) (nz : φ ≠ 0) (cy : Cyclic W φ) {F G : Y →ₗ[k] k}
    (hf : ∀ l ∈ L, ∀ y, F (W l y) = F y) (hg : ∀ l ∈ L, ∀ y, G (W l y) = G y)
    (eq : F φ = G φ) : F = G := by
  apply LinearMap.ext_on_range cy
  intro m
  by_cases e : weight a L m = weight a L 0
  · have hm : m ∈ L := by simpa only [sub_zero] using sep _ _ e
    rw [h _ hm,eq]
  obtain ⟨l,hl⟩ := Function.ne_iff.mp e
  rw [weight_zero w h nz] at hl
  have van (f : Y →ₗ[k] k) (inv : ∀ t ∈ L, ∀ y, f (W t y) = f y) : f (W m φ) = 0 := by
    have p := inv _ l.property (W m φ)
    rw [eigen w h m l,map_smul,smul_eq_mul] at p
    exact (mul_eq_zero.mp (show (weight a L m l - 1) * f (W m φ) = 0 by
      rw [sub_mul,p,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hl)
  rw [van F hf,van G hg]

end
end ACSP.Theta
