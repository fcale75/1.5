import ACSP.CoefficientInvariants
import ACSP.PrincipalMap
import ACSP.AdmissibleDensity
import ACSP.CompactLevel
import ACSP.QuaternionHecke

/-! # The central character on the principal units has odd order -/
namespace ACSP.ClassSet
open Matrix Filter Topology Detection Picard Weil
noncomputable section
variable {P k Y : Type} [NormedField P] [IsUltrametricDist P] [Field k]
    [AddCommGroup Y] [Module k Y]

theorem principal_character_period [ProperSpace P] {p : ℕ} (odd : Odd p) (small : ‖(p:P)‖ < 1)
    (ω : Pˣ →* kˣ) (lc : IsLocallyConstant ω) :
    ∃ b : ℕ, Odd b ∧ ∀ u : Pˣ, ‖u.val - 1‖ < 1 → ω u ^ b = 1 := by
  have : CompactSpace (principalSubgroup P) :=
    isCompact_iff_compactSpace.mp (compact_principal_units P)
  let f : principalSubgroup P → kˣ := fun u => ω u.val
  have fin : (Set.range f).Finite := (lc.comp_continuous continuous_subtype_val).range_finite
  have good : ∀ᶠ n : ℕ in atTop, ∀ c ∈ Set.range f, c ^ (p^n) = 1 := by
    apply fin.eventually_all.mpr
    rintro _ ⟨u,rfl⟩
    filter_upwards [(principal_limit small (d := u.val) u.property).eventually
      ((IsLocallyConstant.iff_eventually_eq _).mp lc 1)] with n hn
    simpa only [f,map_pow,map_one] using hn
  obtain ⟨n,hn⟩ := good.exists
  exact ⟨p^n,odd.pow,fun u hu => hn _ ⟨⟨u,hu⟩,rfl⟩⟩

omit [IsUltrametricDist P] in
theorem scalar_gl_continuous : Continuous (GeneralLinearGroup.scalar (Fin 2) (R := P)) := by
  have c : Continuous (Units.val ∘ GeneralLinearGroup.scalar (Fin 2) (R := P)) := by
    apply continuous_matrix
    intro i j
    simp only [Function.comp_apply,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,diagonal_apply]
    split <;> first | exact Units.continuous_val | exact continuous_const
  refine Units.continuous_iff.mpr ⟨c,?_⟩
  simpa only [Function.comp_def,map_inv] using c.comp (continuous_inv : Continuous (Inv.inv : Pˣ → Pˣ))

variable [IsAlgClosed k] [Nontrivial Y] (τ : GL (Fin 2) P →* Y ≃ₗ[k] Y)

omit [IsUltrametricDist P] in
theorem gl_central_character [LocallyCompactSpace (GL (Fin 2) P)]
    [TotallyDisconnectedSpace (GL (Fin 2) P)]
    (sn : Smooth τ) (adm : Admissible τ) (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) :
    ∃ ω : Pˣ →* kˣ, IsLocallyConstant ω ∧
      ∀ u y, τ (GeneralLinearGroup.scalar (Fin 2) u) y = (ω u).val • y := by
  obtain ⟨y,ny⟩ := exists_ne (0 : Y)
  have near : ∀ᶠ g in 𝓝 (1 : GL (Fin 2) P), τ g y = y := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (sn y) 1] with g hg
    exact hg.trans (by simp)
  obtain ⟨U,cp,fix⟩ := compact_level near
  have := adm U cp
  have ex : ∃ z ∈ fixedSpace τ U.toSubgroup, z ≠ 0 := ⟨y,fun _ h => fix h,ny⟩
  let s := GeneralLinearGroup.scalar (Fin 2) (R := P)
  have each (u : Pˣ) : ∃ a : kˣ, ∀ z, τ (s u) z = a.val • z := by
    obtain ⟨a,h⟩ := local_schur τ ir ex (τ (s u)).toLinearMap (fun g x => by
      change τ g (τ (s u) x) = τ (s u) (τ g x)
      rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,
        (central_scalar u g).eq])
    have nz : a ≠ 0 := by
      intro z
      apply ny
      apply (τ (s u)).injective
      exact (h y).trans (by rw [z,zero_smul,map_zero])
    exact ⟨Units.mk0 a nz,h⟩
  choose c hc using each
  let ω : Pˣ →* kˣ := {
    toFun := c
    map_one' := Units.ext (smul_left_injective k ny (by
      dsimp only
      rw [← hc,map_one,map_one,Units.val_one,one_smul]; rfl))
    map_mul' := fun u v => Units.ext (smul_left_injective k ny (by
      dsimp only
      rw [← hc,map_mul,map_mul,LinearEquiv.mul_apply,hc u,hc v,Units.val_mul,mul_smul])) }
  refine ⟨ω,?_,hc⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
    ((sn y).comp_continuous scalar_gl_continuous) u] with v hv
  exact Units.ext (smul_left_injective k ny ((hc v y).symm.trans (hv.trans (hc u y))))

end
end ACSP.ClassSet
