import ACSP.OddComplexPoints

/-! # Change of coordinates away from the Hecke prime

The point spaces stay fixed. Only their uniformization changes.
In particular the finite coverings and the two maps are literally
the same continuous maps. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {I Γ R S D k : Type} [Group Γ] [Group R] [Group S] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {q : ℕ} {a : GroupAt ℚ_[t] I}
    {δ : Γ →* R} {ε : Γ →* S} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
variable [TopologicalSpace R] [TopologicalSpace S] (e : S ≃ₜ* R)
    (diag : ∀ γ, e (ε γ) = δ γ)
local notation "B" => U.comap e.toMulEquiv.toMonoidHom
variable {V W : LocalLevel t I}
attribute [local instance] OrbitSpace.top

def changeRaw (D : Type) [TopologicalSpace D] (t : ℕ) [Fact t.Prime] (I : Type) :
    ((R × GroupAt ℚ_[t] I) × D) ≃ₜ ((S × GroupAt ℚ_[t] I) × D) :=
  (e.toHomeomorph.symm.prodCongr (Homeomorph.refl _)).prodCongr (Homeomorph.refl _)

include diag in
omit [TopologicalSpace D] in
theorem change_related (z w : (R × G) × D) :
    related ε τ (B) V ((e.symm z.1.1,z.1.2),z.2) ((e.symm w.1.1,w.1.2),w.2) ↔
      related δ τ U V z w := by
  rcases z with ⟨⟨r,g⟩,x⟩
  rcases w with ⟨⟨s,h⟩,y⟩
  constructor
  · rintro ⟨γ,⟨u,b⟩,hu,H,K⟩
    refine ⟨γ,(e u,b),hu,Prod.ext ?_ (show g = τ γ * h * b from congrArg Prod.snd H),K⟩
    have he : e.symm r = ε γ * e.symm s * u := congrArg Prod.fst H
    have hr := congrArg e he
    rw [e.apply_symm_apply,map_mul,map_mul,diag,e.apply_symm_apply] at hr
    exact hr
  rintro ⟨γ,⟨u,b⟩,hu,H,K⟩
  refine ⟨γ,(e.symm u,b),?_,Prod.ext ?_ (show g = τ γ * h * b from congrArg Prod.snd H),K⟩
  · change e (e.symm u) ∈ U ∧ b ∈ V.group
    rw [e.apply_symm_apply]
    exact hu
  apply e.injective
  change e (e.symm r) = e (ε γ * e.symm s * e.symm u)
  rw [e.apply_symm_apply,map_mul,map_mul,diag,e.apply_symm_apply,e.apply_symm_apply]
  exact congrArg Prod.fst H

def OrbitSpace.changeAway (diag : ∀ γ, e (ε γ) = δ γ)
    (X : OrbitSpace ε τ (B) D V) : OrbitSpace δ τ U D V where
  points := X.points
  uniformize := X.uniformize.comp (ContinuousMap.mk (changeRaw e D t I)
    (changeRaw e D t I).continuous)
  quotient := X.quotient.comp (changeRaw e D t I).isQuotientMap
  fibers z w := (X.fibers _ _).trans (change_related e diag z w)

variable [IsTopologicalGroup R] [IsTopologicalGroup S] [ContinuousConstSMul Γ D]

include diag in
theorem change_translate (X : OrbitSpace ε τ (B) D V) (Y : OrbitSpace ε τ (B) D W)
    (op : IsOpen (U : Set R)) (h : V.allows W a) :
    (X.changeAway e diag).translate (Y.changeAway e diag) op h =
      X.translate Y (op.preimage e.continuous) h := by
  apply DFunLike.coe_injective
  apply (X.changeAway e diag).ext_map
  intro r b d
  rw [OrbitSpace.translate_point]
  exact (X.translate_point Y (op.preimage e.continuous) h (e.symm r) b d).symm

variable [Fintype I]
attribute [local instance] PrincipalLevelSpectrum.ringZ
local notation "Z" j => Subring.center (HeckeFunction (fullLevel t I j) k)

include diag in
theorem change_localized (X : OrbitSpace ε τ (B) D (P q))
    (L : ∀ a, OrbitSpace ε τ (B) D (J q a)) (op : IsOpen (U : Set R))
    (n : Ideal (Z q)) [n.IsMaximal] :
    (OrbitSpace.diagram op (X.changeAway e diag) (fun a => (L a).changeAway e diag)).localized n ↔
      (OrbitSpace.diagram (op.preimage e.continuous) X L).localized n := by
  unfold ComplexLevel.localized ComplexLevel.weighted ComplexLevel.operatorAt
  simp only [OrbitSpace.diagram,change_translate e diag]
  rfl

end
end ACSP.Picard.Sim.Ball.DoubleCosets
