import ACSP.Indicator

/-!
# Local averages by contraction into a compact group

One compact group with invertible finite quotient orders suffices.
The unipotent subgroup itself need not be compact. Conjugate any
finite set of its elements into the fixed compact group.
-/
namespace ACSP.Frequency
open Filter Topology

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (χ : G →* kˣ)
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [TotallyDisconnectedSpace K]

theorem averages_by_map
    (orders : ∀ N : OpenNormalSubgroup K, (Nat.card (K ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (maps : ∀ S : Set G, S.Finite → ∃ H : Subgroup G, S ⊆ H ∧
      ∃ f : H →* K, ∀ x : V, ∃ U : Set K, IsOpen U ∧ 1 ∈ U ∧
        ∀ a, f a ∈ U → twist ρ χ a.val x = x) :
    LocalAverages ρ χ := by
  classical
  intro S fs T ft
  obtain ⟨H,hs,f,small⟩ := maps S fs
  choose U op one fix using small
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ft.isOpen_biInter (fun x _ => op x)) (Set.mem_iInter₂.mpr (fun x _ => one x))
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : Finite (K ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let _ := Fintype.ofFinite (K ⧸ M)
  let p := (QuotientGroup.mk' M).comp f
  let _ := Fintype.ofFinite p.range
  have unit : (Fintype.card (K ⧸ M) : k) ≠ 0 := by rw [← Nat.card_eq_fintype_card]; exact orders N
  refine ⟨H,hs,p.range,_,_,p.rangeRestrict,p.rangeRestrict_surjective,
    subgroup_order_unit unit p.range,?_⟩
  intro a b eq x hx
  have h : p a = p b := congrArg Subtype.val eq
  have mem : f (b⁻¹*a) ∈ M := by
    apply (QuotientGroup.eq_one_iff _).mp
    change p (b⁻¹*a) = 1
    rw [map_mul,map_inv,h,inv_mul_cancel]
  have e := fix x (b⁻¹*a) (Set.mem_iInter₂.mp (sub mem) x hx)
  calc
    _ = twist ρ χ b.val (twist ρ χ (b⁻¹*a).val x) := by
      rw [← twist_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left]
    _ = _ := by rw [e]

theorem compact_averages (μ : K →* V ≃ₗ[k] V) (θ : K →* kˣ)
    (orders : ∀ N : OpenNormalSubgroup K, (Nat.card (K ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (sm : ∀ x, IsLocallyConstant (fun h => μ h x)) (lc : IsLocallyConstant θ) :
    LocalAverages μ θ := by
  apply averages_by_map μ θ orders
  intro S _
  refine ⟨⊤,Set.subset_univ _,(⊤ : Subgroup K).subtype,fun x => ?_⟩
  have smooth : IsLocallyConstant (fun h => twist μ θ h x) :=
    (lc.prodMk (sm x)).comp (fun p => p.1⁻¹.val • p.2)
  exact ⟨_,smooth.isOpen_fiber x,twist_one μ θ x,fun _ e => e⟩

variable {G₀ : Type} [Group G₀] [TopologicalSpace G₀]

theorem unipotent_averages (μ : G₀ →* V ≃ₗ[k] V) (P U : Subgroup G₀)
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (orders : ∀ N : OpenNormalSubgroup P, (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (sm : ∀ x, IsLocallyConstant (fun h => μ h x))
    (contract : ∀ S : Set U, S.Finite → ∃ g : G₀, ∀ u ∈ S, g * u.val * g⁻¹ ∈ P) :
    LocalAverages (μ.comp U.subtype) 1 := by
  apply averages_by_map _ _ orders
  intro S fs
  obtain ⟨g,hg⟩ := contract S fs
  let φ := (MulAut.conj g).toMonoidHom.comp U.subtype
  let H := P.comap φ
  let f : H →* P := (φ.comp H.subtype).codRestrict P (fun a => a.property)
  refine ⟨H,fun u hu => hg u hu,f,fun x => ?_⟩
  have lc : IsLocallyConstant (fun a : P => μ a.val (μ g x)) :=
    (sm _).comp_continuous continuous_subtype_val
  refine ⟨_,lc.isOpen_fiber (μ g x),by simp,?_⟩
  intro a eq
  change μ (g * a.val.val * g⁻¹) (μ g x) = μ g x at eq
  rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,LinearEquiv.mul_apply] at eq
  simpa [twist] using (μ g).injective eq

end ACSP.Frequency
