import ACSP.SmoothInduction
import ACSP.ContractAverages

/-! # Lifting a functional to an eigenvector on a compact subgroup

If l(f) is nonzero and l transforms by a character, the normalized
translates of f can be averaged. The resulting vector is in their span.
We only use invertibility of the orders of finite continuous quotients.
-/
namespace ACSP.Picard.Principal
noncomputable section
variable {G V k : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G →* V ≃ₗ[k] V) (l : V →ₗ[k] k) (S : Set G)

def preserving : Subgroup G where
  carrier := {a | (∀ g, g * a ∈ S ↔ g ∈ S) ∧ ∃ c : kˣ, ∀ v, l (ρ a v) = c.val * l v}
  one_mem' := ⟨by simp,1,by simp⟩
  mul_mem' := by
    rintro a b ⟨ha,c,hc⟩ ⟨hb,d,hd⟩
    exact ⟨fun g => by rw [← mul_assoc,hb,ha],c*d,fun v => by
      rw [map_mul,LinearEquiv.mul_apply,hc,hd,Units.val_mul,mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨ha,c,hc⟩
    refine ⟨fun g => by simpa using (ha (g*a⁻¹)).symm,c⁻¹,fun v => ?_⟩
    have h := hc (ρ a⁻¹ v)
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
    change l v = _ at h
    conv => rhs; rw [h,← mul_assoc,Units.inv_mul,one_mul]

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P]

theorem lift_functional (j : P →* G)
    (orders : ∀ N : OpenNormalSubgroup P, (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (f : V) (nz : l f ≠ 0) (lc : IsLocallyConstant (fun a => ρ (j a) f)) :
    ∃ e, l e ≠ 0 ∧
      (∀ a : P, j a ∈ preserving ρ l S → ∀ c : kˣ,
        (∀ v, l (ρ (j a) v) = c.val * l v) → ρ (j a) e = c.val • e) ∧
      (∀ L : V →ₗ[k] k, L e ≠ 0 →
        ∃ a : P, j a ∈ preserving ρ l S ∧ L (ρ (j a) f) ≠ 0) := by
  classical
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (lc.isOpen_fiber f) (by simp)
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : Finite (P ⧸ M) := M.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let _ := Fintype.ofFinite (P ⧸ M)
  let H := (preserving ρ l S).comap j
  let p := (QuotientGroup.mk' M).comp H.subtype
  let _ := Fintype.ofFinite p.range
  choose s hs using p.rangeRestrict_surjective
  let R := ρ.comp (j.comp H.subtype)
  have same (a b : H) (eq : p.rangeRestrict a = p.rangeRestrict b) : R a f = R b f := by
    have eq' : (⟦a.val⟧ : P ⧸ M) = ⟦b.val⟧ := congrArg Subtype.val eq
    have h : R (a⁻¹*b) f = f := sub (QuotientGroup.eq.mp eq')
    rw [← mul_inv_cancel_left a b,map_mul,LinearEquiv.mul_apply,h]
  have unit : (Fintype.card (P ⧸ M) : k) ≠ 0 := by rw [← Nat.card_eq_fintype_card]; exact orders N
  have live (a : H) : l (R a f) ≠ 0 := by
    obtain ⟨c,hc⟩ := (show j a.val ∈ preserving ρ l S from a.property).2
    exact (hc f).symm ▸ mul_ne_zero c.ne_zero nz
  let w := fun q => (l (R (s q) f))⁻¹ • R (s q) f
  refine ⟨∑ q, w q,?_,?_,?_⟩
  · have h (q) : l (w q) = 1 := by
      dsimp only [w]
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (live _)]
    rw [map_sum]
    simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact Frequency.subgroup_order_unit unit _
  · intro a ha c hc
    let b : H := ⟨a,ha⟩
    have step (q) : R b (w q) = c.val • w (p.rangeRestrict b * q) := by
      have eq := same (s (p.rangeRestrict b * q)) (b * s q) (by rw [hs,map_mul,hs])
      have law (v) : l (R b v) = c.val * l v := hc v
      dsimp only [w]
      rw [eq,map_mul,LinearEquiv.mul_apply,law,map_smul,← mul_smul,
        mul_inv_rev, mul_left_comm,c.ne_zero.isUnit.mul_inv_cancel,mul_one]
    change R b _ = _
    rw [map_sum]
    simp_rw [step]
    rw [← Finset.smul_sum,Fintype.sum_equiv (Equiv.mulLeft (p.rangeRestrict b))
      (fun q => w (p.rangeRestrict b * q)) w (fun _ => rfl)]
  intro L ne
  by_contra! bad
  apply ne
  rw [map_sum]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  dsimp only [w]
  rw [map_smul,show L (R (s q) f) = 0 from bad _ (s q).property,smul_zero]

end
end ACSP.Picard.Principal
