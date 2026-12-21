import ACSP.AllLocalLevels
import ACSP.BallQuotientMaps

/-! # The rational quotient with product level away from and at t -/
namespace ACSP.Picard.Sim.Ball
open Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I

open Singular
namespace DoubleCosets
variable {Γ R D : Type} [Group Γ] [Group R] [TopologicalSpace D] [MulAction Γ D]
    {δ : Γ →* R} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
    {V W L : LocalLevel t I} {a b c : GroupAt ℚ_[t] I}

/-- The discrete set of finite adelic cosets in split coordinates at t. -/
structure Label (δ : Γ →* R) (τ : Γ →* G) (U : Subgroup R) (V : LocalLevel t I) where
  val : (R × G) ⧸ U.prod V.group

instance : TopologicalSpace (Label δ τ U V) := ⊥
instance : DiscreteTopology (Label δ τ U V) := ⟨rfl⟩
instance : MulAction Γ (Label δ τ U V) where
  smul γ z := ⟨(δ.prod τ) γ • z.val⟩
  one_smul z := by
    change (⟨(δ.prod τ) 1 • z.val⟩ : Label δ τ U V) = z
    rw [map_one,one_smul]
  mul_smul γ γ' z := by
    change (⟨(δ.prod τ) (γ*γ') • z.val⟩ : Label δ τ U V) =
      ⟨(δ.prod τ) γ • (δ.prod τ) γ' • z.val⟩
    rw [map_mul,mul_smul]

def label (δ : Γ →* R) (τ : Γ →* G) (U : Subgroup R) (V : LocalLevel t I)
    (r : R) (g : G) : Label δ τ U V := ⟨QuotientGroup.mk (r,g)⟩

theorem label_rep (z : Label δ τ U V) : ∃ r g, z = label δ τ U V r g := by
  obtain ⟨x⟩ := z
  obtain ⟨⟨r,g⟩,rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨r,g,rfl⟩

theorem label_act (γ : Γ) (r : R) (g : G) :
    γ • label δ τ U V r g = label δ τ U V (δ γ*r) (τ γ*g) := rfl

abbrev Space (δ : Γ →* R) (τ : Γ →* G) (U : Subgroup R) (D : Type) [MulAction Γ D]
    (V : LocalLevel t I) := Quotient (MulAction.orbitRel Γ (Label δ τ U V × D))

def point (r : R) (g : G) (d : D) : Space δ τ U D V :=
  Quotient.mk _ (label δ τ U V r g,d)

omit [TopologicalSpace D] in
theorem point_rep (x : Space δ τ U D V) : ∃ r g d, x = point r g d := by
  obtain ⟨⟨z,d⟩,rfl⟩ := Quotient.exists_rep x
  obtain ⟨r,g,rfl⟩ := label_rep z
  exact ⟨r,g,d,rfl⟩

def descend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X]
    [MulAction Γ X] [MulAction Γ Y] (f : X → Y) (eq : ∀ (γ : Γ) x, f (γ • x) = γ • f x) :
    C(Quotient (MulAction.orbitRel Γ (X × D)),Quotient (MulAction.orbitRel Γ (Y × D))) := by
  let F : C(X × D,Y × D) := ⟨fun z => (f z.1,z.2),
    ((continuous_of_discreteTopology (f := f)).comp continuous_fst).prodMk continuous_snd⟩
  let p : X × D → Quotient (MulAction.orbitRel Γ (Y × D)) := fun z => Quotient.mk _ (F z)
  have h : ∀ x y, (MulAction.orbitRel Γ _) x y → p x = p y := by
    intro x y he
    obtain ⟨γ,rfl⟩ := MulAction.orbitRel_apply.mp he
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ,Prod.ext (eq γ y.1).symm rfl⟩)
  exact ⟨Quotient.lift p h,continuous_quot_lift h (continuous_quotient_mk'.comp F.continuous)⟩

def move (h : V.allows W a) (z : Label δ τ U V) : Label δ τ U W :=
  ⟨Quotient.lift (fun p : R × G => (QuotientGroup.mk (p.1,p.2*a) : (R × G) ⧸ U.prod W.group))
    (by
      intro p q e
      have pair := Subgroup.mem_prod.mp (QuotientGroup.leftRel_apply.mp e)
      apply QuotientGroup.eq.mpr
      refine Subgroup.mem_prod.mpr ⟨pair.1,?_⟩
      change (p.2*a)⁻¹ * (q.2*a) ∈ W.group
      simpa only [mul_inv_rev,mul_assoc] using h (p.2⁻¹ * q.2) pair.2)
    z.val⟩

def project (h : V.allows W a) : C(Space δ τ U D V,Space δ τ U D W) :=
  descend (move h) (by
    intro γ z
    obtain ⟨r,g,rfl⟩ := label_rep z
    change label δ τ U W (δ γ*r) (τ γ*g*a) = label δ τ U W (δ γ*r) (τ γ*(g*a))
    rw [mul_assoc])

theorem project_point (h : V.allows W a) (r : R) (g : G) (d : D) :
    project (δ := δ) (τ := τ) (U := U) h (point r g d) = point r (g*a) d := rfl

end DoubleCosets

end
end ACSP.Picard.Sim.Ball
