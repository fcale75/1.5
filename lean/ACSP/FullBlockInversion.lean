import ACSP.QuaternionicTwoPlaces

/-! # Inversion and a block with zero-dimensional complement -/
namespace ACSP.Arithmetic
open Topology Kernel
noncomputable section

/-- The adelic map only needs to be injective and to give the right lattice. -/
theorem kernel_of_level_preimage {R S G A : Type} [Group R] [Group S] [Group G] [Group A]
    [TopologicalSpace G] [TopologicalSpace A] [IsTopologicalGroup G] [IsTopologicalGroup A]
    [T2Space G] [T2Space A] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace A]
    (ρ : R →* G) (σ : S →* A) (U : OpenSubgroup G) (V : OpenSubgroup A)
    (cp : IsCompact (U : Set G)) (cv : IsCompact (V : Set A))
    (α : R ≃* S) (η : G →* A) (ct : Continuous η) (inj : Function.Injective η)
    (eq : ∀ x, σ (α x) = η (ρ x)) (pre : ∀ g, g ∈ U ↔ η g ∈ V) :
    Nonempty ((p ρ U).ker ≃ₜ* (p σ V).ker) := by
  obtain ⟨f,cf,hf,sq⟩ := completion_map ρ U cp σ V cv (i := α.toMonoidHom)
    ct eq (fun g => (pre g).mp)
  have sub (x : lattice σ V) : j ρ U (α.symm x.val) ∈ level ρ U := by
    change ρ (α.symm x.val) ∈ U
    rw [pre,← eq,α.apply_symm_apply]
    exact x.property
  obtain ⟨g,cg,hg⟩ := extend_lattice σ V cv ((j ρ U).comp α.symm.toMonoidHom)
    (level ρ U) (compact ρ U cp) sub
  have l : Function.LeftInverse g f := by
    intro x
    refine (rational_dense ρ (cosetAction ρ U)).induction_on x
      (isClosed_eq (cg.comp cf) continuous_id) ?_
    intro r
    change g (f (j ρ U r)) = j ρ U r
    rw [hf,hg]
    simp
  have r : Function.RightInverse g f := by
    intro x
    refine (rational_dense σ (cosetAction σ V)).induction_on x
      (isClosed_eq (cf.comp cg) continuous_id) ?_
    intro s
    change f (g (j σ V s)) = j σ V s
    rw [hg,MonoidHom.comp_apply,hf]
    simp
  have forward (x : (p ρ U).ker) : f x.val ∈ (p σ V).ker := by
    rw [MonoidHom.mem_ker,sq,MonoidHom.mem_ker.mp x.property,map_one]
  have back (x : (p σ V).ker) : g x.val ∈ (p ρ U).ker := by
    apply inj
    rw [← sq,r x.val,map_one]
    exact x.property
  exact ⟨{ toFun x := ⟨f x.val,forward x⟩
           invFun x := ⟨g x.val,back x⟩
           left_inv x := Subtype.ext (l x.val)
           right_inv x := Subtype.ext (r x.val)
           map_mul' x y := Subtype.ext (map_mul f x.val y.val)
           continuous_toFun := (cf.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (cg.comp continuous_subtype_val).subtype_mk _ }⟩

theorem FiniteAbAway.pullback {ι R S : Type} [Group R] [Group S]
    {M N : LocalGroups ι} {ρ : R →* M.H} {σ : S →* N.H} {v : ι}
    (h : FiniteAbAway σ v) (α : R ≃* S) (i : LocalGroups.Inclusion M N)
    (ontoAt : Function.Surjective (i.b v))
    (eq : ∀ x, σ (α x) = i.hom (ρ x)) : FiniteAbAway ρ v := by
  let H := (M.factor v).incl.range
  let J := (N.factor v).incl.range
  have : H.Normal := (M.factor v).normal
  have : J.Normal := (N.factor v).normal
  have : IsClosed (H : Set M.H) := factor_closed _ (M.inclusion v) (M.projection v)
  have : IsClosed (J : Set N.H) := factor_closed _ (N.inclusion v) (N.projection v)
  obtain ⟨V,cv,fin⟩ := h
  let U : OpenSubgroup M.H := ⟨V.toSubgroup.comap i.hom,V.isOpen.preimage i.continuous⟩
  have cp : IsCompact (U : Set M.H) := i.compact V cv
  let η := QuotientGroup.map H J i.hom (fun x hx => (inclusion_supported i v x).mp hx)
  have ct : Continuous η := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    ((show Continuous (QuotientGroup.mk' J) from QuotientGroup.continuous_mk).comp i.continuous)
  have inj : Function.Injective η := by
    apply (MonoidHom.ker_eq_bot_iff η).mp
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H x
    exact (QuotientGroup.eq_one_iff g).mpr ((inclusion_supported i v g).mpr
      ((QuotientGroup.eq_one_iff (i.hom g)).mp hx))
  have := away_disconnected U H cp
  have := away_disconnected V J cv
  have pre : ∀ g, g ∈ awayLevel U H ↔ η g ∈ awayLevel V J := by
    intro g
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H g
    constructor
    · rintro ⟨y,hy,e⟩
      exact ⟨i.hom y,hy,congrArg η e⟩
    rintro ⟨y,hy,e⟩
    have diff : y * (i.hom x)⁻¹ ∈ J := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' J (y * (i.hom x)⁻¹) = 1
      rw [map_mul,map_inv,show QuotientGroup.mk' J y = QuotientGroup.mk' J (i.hom x) from e,
        mul_inv_cancel]
    obtain ⟨z,hz⟩ := diff
    obtain ⟨u,rfl⟩ := ontoAt z
    let a := (M.factor v).incl u
    have ha : i.hom a = y * (i.hom x)⁻¹ := (i.single v u).trans hz
    have ea : i.hom (a*x) = y := by rw [map_mul,ha,inv_mul_cancel_right]
    exact ⟨a*x,show i.hom (a*x) ∈ V by rwa [ea],
      inj (by change QuotientGroup.mk' J (i.hom (a*x)) = _; rw [ea]; exact e)⟩
  obtain ⟨e⟩ := kernel_of_level_preimage ((QuotientGroup.mk' H).comp ρ)
    ((QuotientGroup.mk' J).comp σ) (awayLevel U H) (awayLevel V J)
    (cp.image (show Continuous (QuotientGroup.mk' H) from QuotientGroup.continuous_mk))
    (cv.image (show Continuous (QuotientGroup.mk' J) from QuotientGroup.continuous_mk))
    α η ct inj (fun x => congrArg (QuotientGroup.mk' J) (eq x)) pre
  exact ⟨U,cp,Finite.of_injective (abEquiv e) (abEquiv e).injective⟩

end
end ACSP.Arithmetic
