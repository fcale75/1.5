import ACSP.BallEquivalence
import ACSP.SpectralConjugation

/-!
# Transport of the principal-series exclusion under rational isomorphisms

Match the groups away from the chosen prime by an isomorphism and use
the inverse image of each level. At the prime allow conjugation.
-/
namespace ACSP.Picard.Sim.Cosets
noncomputable section
variable {T T' B I k : Type} [Group T] [Group T'] [Group B] [Field k]
    {Γ Γ' : Subgroup B} {δ : Γ →* T} {δ' : Γ' →* T'}
    {t : ℕ} [Fact t.Prime] {r : B →* GroupAt ℚ_[t] I}

def inducedCosets (v : T ≃* T') (U : Subgroup T') :
    (T ⧸ U.comap v.toMonoidHom) ≃ (T' ⧸ U) :=
  Quotient.congr v.toEquiv (by
    intro x y
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply,Subgroup.mem_comap,
      MulEquiv.coe_toMonoidHom,map_mul,map_inv]
    rfl)

theorem spectral_equiv (e : Γ ≃* Γ') (v : T ≃* T') (U : Subgroup T')
    (away : ∀ γ, v (δ γ) = δ' (e γ))
    (a : GroupAt ℚ_[t] I) (loc : ∀ γ, r (e γ).val * a = a * r γ.val)
    (c : SpectralInput δ r (U.comap v.toMonoidHom) k)
    (free : Free δ r (U.comap v.toMonoidHom)) : Nonempty (SpectralInput δ' r U k) := by
  let K := U.comap v.toMonoidHom
  let _ : MulAction Γ (T ⧸ K) := left δ K
  let _ : MulAction Γ' (T' ⧸ U) := left δ' U
  let M := Ball.tower (r.comp Γ.subtype) (T ⧸ K) k
  let M' := Ball.tower (r.comp Γ'.subtype) (T' ⧸ U) k
  have act (γ : Γ) (x : T ⧸ K) :
      inducedCosets v U (γ • x) = e γ • inducedCosets v U x := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
    change (QuotientGroup.mk (v (δ γ * y)) : T' ⧸ U) = QuotientGroup.mk (δ' (e γ) * v y)
    rw [map_mul,away]
  let h : Ball.Equivalence (r.comp Γ.subtype) (T ⧸ K) (r.comp Γ'.subtype) (T' ⧸ U) :=
    ⟨e,inducedCosets v U,a,act,loc⟩
  obtain ⟨j,hj,comm⟩ := h.pullback M M'
  exact ⟨{ spectral := fun _ => PrincipalExclusion.restrict (c.spectral free) j hj comm }⟩

end
end ACSP.Picard.Sim.Cosets
