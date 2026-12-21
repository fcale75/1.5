import ACSP.Cover
import ACSP.Frequency

/-!
# Comparison on the complementary symplectic group

Compare the original action and the Weil action directly on the central
quotient. Equality on the lifted upper shears gives a closed normal
subgroup of the double cover surjecting onto the base. This avoids
choosing a tensor decomposition of the multiplicity space.
-/
namespace ACSP.Cover

variable {E H : Type*} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
    [IsTopologicalGroup E] {p : E →* H} {σ : E}

theorem closed_surjective (c : DoubleCover p σ) (U : Subgroup E)
    (cl : IsClosed (U : Set E)) (surj : ∀ h : H, ∃ u ∈ U, p u = h) : U = ⊤ := by
  by_cases sign : σ ∈ U
  · apply top_unique
    intro e _
    obtain ⟨u,hu,eq⟩ := surj (p e)
    have h : p (e * u⁻¹) = 1 := by rw [map_mul,map_inv,eq,mul_inv_cancel]
    have mem : e * u⁻¹ ∈ U := by
      rcases (c.ker _).mp h with r|r
      · rw [r]; exact U.one_mem
      · rw [r]; exact sign
    simpa using U.mul_mem mem hu
  · have other : (U : Set E)ᶜ = (fun e => σ⁻¹ * e) ⁻¹' (U : Set E) := by
      ext e
      change e ∉ U ↔ σ⁻¹ * e ∈ U
      constructor
      · intro ne
        obtain ⟨u,hu,eq⟩ := surj (p e)
        have h : p (e * u⁻¹) = 1 := by rw [map_mul,map_inv,eq,mul_inv_cancel]
        rcases (c.ker _).mp h with r|r
        · exact (ne ((mul_inv_eq_one.mp r).symm ▸ hu)).elim
        · rw [← r,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
          exact hu
      · intro h he
        apply sign
        simpa using U.mul_mem he (U.inv_mem h)
    apply open_surjective c U _ surj
    rw [← isClosed_compl_iff,other]
    exact cl.preimage (continuous_const.mul continuous_id)

variable {k Y : Type*} [Field k] [AddCommGroup Y] [Module k Y]
    (ρ : H →* Y ≃ₗ[k] Y) (ω : E →* Y ≃ₗ[k] Y)

def agreement (p : E →* H) : Subgroup E where
  carrier := {g | ρ (p g) = ω g}
  one_mem' := by simp
  mul_mem' := by
    intro a b (ha : ρ (p a) = ω a) (hb : ρ (p b) = ω b)
    simp only [Set.mem_ofPred_eq,map_mul,ha,hb]
  inv_mem' := by
    intro a (ha : ρ (p a) = ω a)
    simp only [Set.mem_ofPred_eq,map_inv,ha]

theorem comparison (c : DoubleCover p σ)
    (sρ : ∀ v, IsLocallyConstant (fun h => ρ h v))
    (sω : ∀ v, IsLocallyConstant (fun g => ω g v))
    (cov : ∀ a b, ρ (p a) * ω b * (ρ (p a))⁻¹ = ω (a*b*a⁻¹))
    (S : Set E) (gen : Subgroup.normalClosure (p '' S) = ⊤)
    (same : ∀ a ∈ S, ρ (p a) = ω a) : ∀ a, ρ (p a) = ω a := by
  let J := agreement ρ ω p
  have normal : J.Normal := by
    constructor
    intro b (hb : ρ (p b) = ω b) a
    change ρ (p (a*b*a⁻¹)) = ω (a*b*a⁻¹)
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,hb,cov]
  have : (J.map p).Normal := normal.map p c.onto
  have full : J.map p = ⊤ := by
    apply top_unique
    rw [← gen]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,same a ha,rfl⟩
  have cl : IsClosed (J : Set E) := by
    have eq : (J : Set E) = ⋂ v : Y, {a | ρ (p a) v - ω a v = 0} := by
      ext a
      change ρ (p a) = ω a ↔ _
      simp only [Set.mem_iInter,Set.mem_ofPred_eq,sub_eq_zero]
      exact ⟨fun h v => by rw [h],LinearEquiv.ext⟩
    rw [eq]
    exact isClosed_iInter (fun v =>
      (((sρ v).comp_continuous c.continuous).sub (sω v)).isClosed_fiber 0)
  have all := closed_surjective c J cl (fun h => Subgroup.mem_map.mp (show h ∈ J.map p by
    rw [full]; trivial))
  exact fun a => show a ∈ J by rw [all]; trivial

omit [TopologicalSpace E] [TopologicalSpace H] [IsTopologicalGroup E] in
theorem force_two (ℓ : ℕ) [CharP k ℓ] (same : ∀ a, ρ (p a) = ω a)
    (ker : p σ = 1) (negative : ∀ v, ω σ v = -v) (v : Y) (nz : v ≠ 0) : ℓ = 2 := by
  have e := same σ
  rw [ker,map_one] at e
  have h : v = -v := (congrArg (fun f : Y ≃ₗ[k] Y => f v) e).trans (negative v)
  have z : (2 : k) • v = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact h
  have two : (2 : k) = 0 := (smul_eq_zero.mp z).resolve_right nz
  exact CharP.eq k (inferInstance : CharP k ℓ)
    ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using two))

end ACSP.Cover
