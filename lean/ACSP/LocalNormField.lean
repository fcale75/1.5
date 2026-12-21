import ACSP.NormCosets

/-! # The local cyclic extension cut out by the action on the global field -/
namespace ACSP.LocalIndex
open Filter Topology IntermediateField
noncomputable section
variable {E L K : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    [IsGalois E L] [Field K] [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

omit [CharZero K] in
theorem kernel_open (j : L →+* Ω) (ρ : Γ →* Gal(L/E))
    (act : ∀ g x, j (ρ g x) = g (j x)) :
    IsOpen (ρ.ker : Set Γ) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  let b := Module.finBasis E L
  have fix : ∀ᶠ g : Γ in 𝓝 1, ∀ i, ρ g (b i) = b i := by
    apply eventually_all.mpr
    intro i
    have h := (stabilizer_isOpen_of_isIntegral (K := K) (j (b i))).mem_nhds
      (show (1 : Γ) ∈ MulAction.stabilizer Γ (j (b i)) from Subgroup.one_mem _)
    filter_upwards [h] with g hg
    exact j.injective ((act g _).trans hg)
  filter_upwards [fix] with g hg
  have eq : (ρ g).toLinearMap = LinearMap.id := b.ext hg
  exact MonoidHom.mem_ker.mpr (AlgEquiv.ext fun x => DFunLike.congr_fun eq x)

set_option maxHeartbeats 750000 in
theorem local_field [IsCyclic Gal(L/E)] (i : E →+* K) (j : L →+* Ω)
    (base : ∀ x, j (algebraMap E L x) = algebraMap K Ω (i x))
    (ρ : Γ →* Gal(L/E)) (act : ∀ g x, j (ρ g x) = g (j x)) :
    ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧ IsGalois K M ∧
      IsCyclic Gal(M/K) ∧ Module.finrank K M = Nat.card ρ.range ∧
      (∀ x : M, ∀ g ∈ ρ.ker, g x.val = x.val) ∧
      ∀ a : Lˣ, Units.map i (Units.map (Algebra.norm E) a) ∈
        (Units.map (Algebra.norm K (S := M))).range := by
  have op := kernel_open j ρ act
  let H : ClosedSubgroup Γ := ⟨ρ.ker,ρ.ker.isClosed_of_isOpen op⟩
  let M := fixedField ρ.ker
  have eq : M.fixingSubgroup = ρ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have fd : FiniteDimensional K M :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [eq]; exact op)
  have gal : IsGalois K M := (InfiniteGalois.normal_iff_isGalois _).mp (by rw [eq]; infer_instance)
  let e : ρ.range ≃* Gal(M/K) := (QuotientGroup.quotientKerEquivRange ρ).symm.trans
    (InfiniteGalois.normalAutEquivQuotient H)
  refine ⟨M,fd,gal,isCyclic_of_surjective e e.surjective,
    (IsGalois.card_aut_eq_finrank K M).symm.trans (Nat.card_congr e.symm.toEquiv),
    fun x => (mem_fixedField_iff _ _).mp x.property,?_⟩
  have lands (x : L) : j x ∈ M := by
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    rw [← act,MonoidHom.mem_ker.mp hg]
    rfl
  let f : L →+* M := j.codRestrict M lands
  apply norm_map i f (fun x => Subtype.ext (base x)) ρ.range e.symm.toEquiv
  intro s x
  obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω s
  have val : e.symm (AlgEquiv.restrictNormalHom M g) = ρ.rangeRestrict g := by
    apply e.symm_apply_eq.mpr
    change _ = InfiniteGalois.normalAutEquivQuotient H
      ((QuotientGroup.quotientKerEquivRange ρ).symm
        ((QuotientGroup.quotientKerEquivRange ρ) (QuotientGroup.mk g)))
    rw [MulEquiv.symm_apply_apply]
    rfl
  apply Subtype.ext
  change j ((e.symm _).val x) = _
  rw [val]
  exact (act g x).trans (g.restrictNormal_commutes M (f x)).symm

end
end ACSP.LocalIndex
