import ACSP.CentralStabilizer
import ACSP.CharacterTransfer
import ACSP.RationalCoordinates

/-! # Transport of centrality under a simultaneous change of rational and adelic coordinates -/
namespace ACSP.Arithmetic
open Topology
noncomputable section

variable {R S G A : Type} [Group R] [Group S] [Group G] [Group A]
    [TopologicalSpace G] [TopologicalSpace A] [IsTopologicalGroup G] [IsTopologicalGroup A]
    [T2Space G] [T2Space A] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace A]

theorem central_change (ρ : R →* G) (σ : S →* A) (U : OpenSubgroup G) (V : OpenSubgroup A)
    (cp : IsCompact (U : Set G)) (cv : IsCompact (V : Set A))
    (α : R ≃* S) (η : G →* A) (ct : Continuous η) (inj : Function.Injective η)
    (eq : ∀ x, σ (α x) = η (ρ x)) (pre : ∀ g, g ∈ U ↔ η g ∈ V)
    (cen : (p ρ U).ker ≤ Subgroup.center _) : (p σ V).ker ≤ Subgroup.center _ := by
  obtain ⟨f,_,sur,sq⟩ := change_target ρ U cp (σ.comp α.toMonoidHom) V cv ct eq pre
  obtain ⟨e,comm⟩ := change_completion σ V cv α
  let h := e.toMulEquiv.toMonoidHom.comp f
  have onto : Function.Surjective h := e.surjective.comp sur
  intro x hx
  obtain ⟨a,rfl⟩ := onto x
  have ha : a ∈ (p ρ U).ker := by
    apply MonoidHom.mem_ker.mpr
    apply inj
    rw [← sq,← comm,map_one]
    exact hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨b,rfl⟩ := onto y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp (cen ha) b]

omit [T2Space G] [T2Space A] in
theorem CentralModulo.transport {ρ : R →* G} {σ : S →* A}
    {H : Subgroup G} {J : Subgroup A} [J.Normal]
    (cl : IsClosed (H : Set G)) (cl' : IsClosed (J : Set A))
    (α : R ≃* S) (e : G ≃ₜ* A) (eq : ∀ x, σ (α x) = e (ρ x))
    (part : ∀ x, x ∈ H ↔ e x ∈ J) (h : CentralModulo ρ H) : CentralModulo σ J := by
  obtain ⟨hn,U,cp,cen⟩ := h
  let f := e.toMulEquiv.toMonoidHom
  let V : OpenSubgroup A := {
    toSubgroup := U.toSubgroup.map f
    isOpen' := e.toHomeomorph.isOpenMap _ U.isOpen }
  have cv : IsCompact (V : Set A) := cp.image e.continuous
  have sub : H ≤ J.comap f := fun x hx => (part x).mp hx
  let η := QuotientGroup.map H J f sub
  have ct : Continuous η := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    ((show Continuous (QuotientGroup.mk' J) from QuotientGroup.continuous_mk).comp e.continuous)
  have inj : Function.Injective η := by
    apply (MonoidHom.ker_eq_bot_iff η).mp
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H x
    exact (QuotientGroup.eq_one_iff g).mpr ((part g).mpr ((QuotientGroup.eq_one_iff (e g)).mp hx))
  have := away_disconnected U H cp
  have := away_disconnected V J cv
  refine ⟨inferInstance,V,cv,central_change _ _ _ _
    (cp.image (show Continuous (QuotientGroup.mk' H) from QuotientGroup.continuous_mk))
    (cv.image (show Continuous (QuotientGroup.mk' J) from QuotientGroup.continuous_mk))
    α η ct inj ?_ ?_ cen⟩
  · intro x
    exact congrArg (QuotientGroup.mk' J) (eq x)
  intro g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨f x,⟨x,hx,rfl⟩,rfl⟩
  rintro ⟨_,⟨x,hx,rfl⟩,he⟩
  exact ⟨x,hx,inj he⟩

end
end ACSP.Arithmetic
