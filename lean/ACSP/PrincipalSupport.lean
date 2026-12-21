import ACSP.EigenfunctionalAverage

/-! # Removing a stratum from the support of an eigenfunctional

On each point h of the compact support on the stratum, exhibit a right
translation a with h a = b h for an upper triangular b. The characters
of a and b must differ. A single compact subgroup must contain all a,
but the translations themselves may vary with h.
-/
namespace ACSP.Picard.Principal
noncomputable section
variable {G k T : Type} [Group G] [Field k] [CommGroup T] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} {τ : T →* G} {χ : T →* kˣ}
    {S K : Set G} (l : space U τ χ →ₗ[k] k)

def supported (S : Set G) : Prop :=
  ∀ f : space U τ χ, (∀ g ∈ S, f.val g = 0) → l f = 0

def covariant : Prop :=
  ∀ u ∈ U, ∀ t f, l (series U τ χ (u * τ t) f) = (χ t).val * l f

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P]

theorem remove_stratum (iw : Iwasawa U τ K)
    (left : ∀ u ∈ U, ∀ t h, u * τ t * h ∈ S → h ∈ S)
    (right : ∀ u ∈ U, ∀ t h, h * (τ t * u) ∈ S ↔ h ∈ S)
    (law : covariant l) (prev : supported l S)
    (j : P →* G) (ct : Continuous j)
    (orders : ∀ N : OpenNormalSubgroup P, (Nat.card (P ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0)
    (f : space U τ χ) (a b : T) (ne : χ a ≠ χ b)
    (test : ∀ h ∈ K, h ∈ S → f.val h ≠ 0 →
      ∃ p : P, (∃ u ∈ U, j p = τ a * u) ∧ ∃ v ∈ U, h * j p = v * τ b * h) :
    l f = 0 := by
  classical
  let R := series U τ χ
  by_contra nz
  obtain ⟨e,live,eig,overlap⟩ := lift_functional R l S j orders f nz
    ((smooth U τ χ f).comp_continuous ct)
  apply live
  apply prev
  intro g gs
  by_contra eg
  let L := (LinearMap.proj g).comp (space U τ χ).subtype
  obtain ⟨p,hp,fp⟩ := overlap L eg
  have sp := (hp.1 g).mpr gs
  obtain ⟨c,hc⟩ := hp.2
  have ep : e.val (g * j p) ≠ 0 := by
    have h := congrFun (congrArg Subtype.val (eig p hp c hc)) g
    exact h.symm ▸ (show (c.val • e).val g ≠ 0 from mul_ne_zero c.ne_zero eg)
  change f.val (g * j p) ≠ 0 at fp
  obtain ⟨z,hz,t,h,hk,eq⟩ := iw (g * j p)
  rw [eq] at sp fp ep
  rw [f.property.2 z hz] at fp
  rw [e.property.2 z hz] at ep
  obtain ⟨q,⟨u,hu,eq₁⟩,v,hv,eq₂⟩ :=
    test h hk (left z hz t h sp) (right_ne_zero_of_mul fp)
  have rule (w) : l (R (j q) w) = (χ a).val * l w := by
    have diag (w) : l (R (τ a) w) = (χ a).val * l w := by
      simpa only [one_mul] using law 1 U.one_mem a w
    have un : l (R u w) = l w := by
      simpa only [map_one,mul_one,Units.val_one,one_mul] using law u hu 1 w
    rw [eq₁,map_mul,LinearEquiv.mul_apply,diag,un]
  have mem : j q ∈ preserving R l S :=
    ⟨fun y => by rw [eq₁]; exact right u hu a y,χ a,rule⟩
  have same := congrFun (congrArg Subtype.val (eig q mem _ rule)) h
  change e.val (h * j q) = (χ a).val * e.val h at same
  rw [eq₂,e.property.2 v hv] at same
  exact ne (Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul ep) same.symm))

theorem scalar_of_support
    (support : ∀ l : space U τ χ →ₗ[k] k, covariant l → supported l {1})
    (D : Module.End k (space U τ χ))
    (comm : ∀ g f, series U τ χ g (D f) = D (series U τ χ g f)) :
    ∃ c : k, ∀ f, D f = c • f := by
  let L := ((LinearMap.proj (1 : G)).comp (space U τ χ).subtype).comp D
  have law : covariant L := by
    intro u hu t f
    change (D (series U τ χ _ f)).val 1 = _ * (D f).val 1
    rw [← comm]
    change (D f).val (1 * (u * τ t)) = _
    rw [one_mul,← mul_one (u * τ t),(D f).property.2 u hu]
  have zero (f : space U τ χ) (hf : f.val 1 = 0) : L f = 0 :=
    support L law f (by simpa using hf)
  suffices ∃ c : k, ∀ f : space U τ χ, L f = c * f.val 1 by
    obtain ⟨c,hc⟩ := this
    refine ⟨c,fun f => Subtype.ext (funext fun g => ?_)⟩
    have h := hc (series U τ χ g f)
    change (D (series U τ χ g f)).val 1 = _ at h
    rw [← comm] at h
    change (D f).val (1*g) = c * f.val (1*g) at h
    rwa [one_mul] at h
  by_cases h : ∀ f : space U τ χ, f.val 1 = 0
  · exact ⟨0,fun f => (zero f (h f)).trans (zero_mul _).symm⟩
  push Not at h
  obtain ⟨v,hv⟩ := h
  refine ⟨L v / v.val 1,fun f => ?_⟩
  have e := zero (v.val 1 • f - f.val 1 • v) (sub_eq_zero.mpr (mul_comm _ _))
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
  rw [div_mul_eq_mul_div,eq_div_iff hv,mul_comm,e,mul_comm]

end
end ACSP.Picard.Principal
