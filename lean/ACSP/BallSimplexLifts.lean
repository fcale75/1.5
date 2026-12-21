import ACSP.DoubleQuotientDescent
import ACSP.SpectralH1Surface

/-! # Lifting a singular simplex to a single copy of the symmetric domain -/
namespace ACSP.Picard.Sim.Ball
open Singular Labels CosetInduction Filter
noncomputable section
variable {Γ I X D k : Type} [Group Γ] [MulAction Γ X] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {τ : Γ →* GroupAt ℚ_[t] I}
    {q n : ℕ}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" => fullLevel t I q

namespace Copies
variable {Z : Type} [TopologicalSpace Z]

def sheet (τ : Γ →* GroupAt ℚ_[t] I) (q : ℕ) (x : X) (g : G) (p : C(Z,D)) :
    C(Z,Copies τ X D q) :=
  ⟨fun z => (atPoint τ q x g,p z),continuous_const.prodMk p.continuous⟩

def simplex (τ : Γ →* GroupAt ℚ_[t] I) (q : ℕ) (x : X) (g : G) (p : C(Z,D)) :
    C(Z,Base τ X D q) :=
  ⟨fun z => Quotient.mk _ (sheet τ q x g p z),continuous_quotient_mk'.comp
    (sheet τ q x g p).continuous⟩

theorem simplex_project {a : G} (h : Admits n q a) (x : X) (g : G) (p : C(Z,D)) :
    h.proj.comp (simplex τ n x g p) = simplex τ q x (g*a) p := rfl

variable [T2Space D] [LocallyCompactSpace D] [ContinuousConstSMul Γ D]
    [ProperlyDiscontinuousSMul Γ (Copies τ X D q)] [IsCancelSMul Γ (Copies τ X D q)]

theorem quotient_cover :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ (Copies τ X D q))) Γ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem exists_simplex [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (s : C(Z,Base τ X D q)) :
    ∃ (x : X) (g : G) (p : C(Z,D)), s = simplex τ q x g p := by
  let z := Classical.arbitrary Z
  obtain ⟨w,hw⟩ := Quotient.exists_rep (s z)
  obtain ⟨v,⟨_,hv⟩,_⟩ := quotient_cover.isCoveringMap.existsUnique_continuousMap_lifts s z w hw
  have lc : IsLocallyConstant (fun i => (v i).1) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuous_fst.comp v.continuous)
  obtain ⟨x,g,hg⟩ := Labels.every (v z).1
  refine ⟨x,g,⟨fun i => (v i).2,continuous_snd.comp v.continuous⟩,ContinuousMap.ext fun i => ?_⟩
  apply (congrFun hv i).symm.trans
  exact congrArg (Quotient.mk (MulAction.orbitRel Γ _))
    (Prod.ext ((lc.apply_eq_of_preconnectedSpace i z).trans hg) rfl)

theorem simplex_change [ConnectedSpace Z]
    {x y : X} {g h : G} {p r : C(Z,D)}
    (e : simplex τ q x g p = simplex τ q y h r) :
    ∃ (γ : Γ) (u : G), u ∈ K ∧ x = γ • y ∧ g = τ γ * h * u ∧ ∀ z, p z = γ • r z := by
  let z := Classical.arbitrary Z
  let a := sheet τ q x g p
  let b := sheet τ q y h r
  have same (i : Z) : Quotient.mk (MulAction.orbitRel Γ _) (a i) = Quotient.mk _ (b i) :=
    DFunLike.congr_fun e i
  obtain ⟨γ,hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (same z))
  have all : (fun i => γ • b i) = ⇑a :=
    quotient_cover.isCoveringMap.eq_of_comp_eq (b.continuous.const_smul γ) a.continuous
      (funext fun i => (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ,rfl⟩)).trans
        (same i).symm) z hγ
  have he : (QuotientGroup.mk (τ γ * h) : (G) ⧸ K) = QuotientGroup.mk g :=
    congrArg (fun w : Copies τ X D q => w.1.localCoset) hγ
  exact ⟨γ,(τ γ*h)⁻¹*g,QuotientGroup.eq.mp he,
    (congrArg (fun w : Copies τ X D q => w.1.away) hγ).symm,
    (mul_inv_cancel_left _ _).symm,fun i => (congrArg Prod.snd (congrFun all i)).symm⟩

end Copies
end
end ACSP.Picard.Sim.Ball
