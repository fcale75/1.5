import ACSP.HeckeCoveringMaps
import ACSP.SplitCosetMaps

/-! # Product adelic coordinates at both levels of the correspondence

Splitting the away and local cosets is compatible with both projections,
including the nonprincipal subgroup K ∩ aKa⁻¹. -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel
noncomputable section
variable {I Γ R D k : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    [Field k] {t : ℕ} [Fact t.Prime] [Fintype I] {q : ℕ} {a : GroupAt ℚ_[t] I}
    (δ : Γ →* R) (τ : Γ →* GroupAt ℚ_[t] I) (U : Subgroup R)
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
local notation "Y" q => Space δ τ U D (P q)
local notation "M" q:max a:max => Space δ τ U D (J q a)
variable [MulAction Γ (R ⧸ U)] (act : ∀ γ r, γ • (QuotientGroup.mk r : R ⧸ U) =
    QuotientGroup.mk (δ γ * r))

def principalHomeo (q : ℕ) : Base τ (R ⧸ U) D q ≃ₜ Y q where
  toFun := joinMap δ τ U act q
  invFun := splitMap δ τ U act q
  left_inv x := DFunLike.congr_fun (section_map δ τ U act q) x
  right_inv x := DFunLike.congr_fun (retract_map δ τ U act q) x
  continuous_toFun := (joinMap δ τ U act q).continuous
  continuous_invFun := (splitMap δ τ U act q).continuous

def splitMark (q : ℕ) (a : G) (z : Label δ τ U (J q a)) :
    Correspondence.Mark τ (R ⧸ U) q a :=
  let p := QuotientGroup.prodEquiv U (J q a).group z.val
  ⟨p.1,p.2⟩

def pairMark (q : ℕ) (a : G) (z : Correspondence.Mark τ (R ⧸ U) q a) :
    Label δ τ U (J q a) :=
  ⟨(QuotientGroup.prodEquiv U (J q a).group).symm (z.away,z.localCoset)⟩

def splitMiddle (q : ℕ) (a : G) : C(M q a,Correspondence.Middle τ (R ⧸ U) D q a) :=
  descend (splitMark δ τ U q a) (by
    intro γ z
    obtain ⟨r,g,rfl⟩ := label_rep z
    change Correspondence.mark τ q a (QuotientGroup.mk (δ γ*r) : R ⧸ U) (τ γ*g) =
      Correspondence.mark τ q a (γ • (QuotientGroup.mk r : R ⧸ U)) (τ γ*g)
    rw [act])

def pairMiddle (q : ℕ) (a : G) : C(Correspondence.Middle τ (R ⧸ U) D q a,M q a) :=
  descend (pairMark δ τ U q a) (by
    intro γ z
    obtain ⟨x,g,rfl⟩ := Correspondence.mark_rep z
    obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective x
    change pairMark δ τ U q a (Correspondence.mark τ q a (γ • (QuotientGroup.mk r : R ⧸ U)) (τ γ*g)) =
      label δ τ U (J q a) (δ γ*r) (τ γ*g)
    rw [act]
    rfl)

def middleHomeo (q : ℕ) (a : G) : Correspondence.Middle τ (R ⧸ U) D q a ≃ₜ M q a where
  toFun := pairMiddle δ τ U act q a
  invFun := splitMiddle δ τ U act q a
  left_inv w := by
    obtain ⟨⟨m,d⟩,rfl⟩ := Quotient.exists_rep w
    obtain ⟨x,g,rfl⟩ := Correspondence.mark_rep m
    obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  right_inv w := by
    obtain ⟨r,g,d,rfl⟩ := point_rep w
    rfl
  continuous_toFun := (pairMiddle δ τ U act q a).continuous
  continuous_invFun := (splitMiddle δ τ U act q a).continuous

theorem project_middle {b : G} (h : (J q a).allows (P q) b)
    (w : Correspondence.Middle τ (R ⧸ U) D q a) :
    project h (middleHomeo δ τ U act q a w) =
      principalHomeo δ τ U act q (Correspondence.leg h w) := by
  obtain ⟨⟨m,d⟩,rfl⟩ := Quotient.exists_rep w
  obtain ⟨x,g,rfl⟩ := Correspondence.mark_rep m
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective x
  rfl

end
end ACSP.Picard.Sim.Ball.DoubleCosets
