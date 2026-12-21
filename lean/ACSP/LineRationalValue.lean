import ACSP.OddKernelFactor

/-! # Evaluating a regular function at a rational point on any open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k : Type} [Field k] {X : Scheme.{0}} {U V W : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} (x : Spec (CommRingCat.of k) ⟶ X)
set_option maxHeartbeats 1200000

namespace RationalValue

theorem over_open (hx : origin x ∈ U) : ⊤ ≤ x ⁻¹ᵁ U := by
  intro z _
  rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
  exact hx

def value (hx : origin x ∈ U) : Γ(X,U) →+* k :=
  (x.appLE U ⊤ (over_open x hx) ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom

theorem restrict_value (h : V ≤ U) (hx : origin x ∈ V) (a : Γ(X,U)) :
    value x hx (X.presheaf.map (homOfLE h).op a) = value x (h hx) a := by
  have t := x.map_appLE (over_open x hx) (homOfLE h).op
  exact congrArg (fun f => (f ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom a) t

theorem constant (rat : x ≫ p = 𝟙 _) (hx : origin x ∈ U) (c : k) :
    value x hx (scalars p U c) = c := by
  let b := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have eq : (b ≫ p.appTop ≫ X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) ≫
      x.appLE U ⊤ (over_open x hx) ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom = 𝟙 _ := by
    rw [Category.assoc,Category.assoc,Scheme.Hom.map_appLE_assoc]
    have h : x.appLE ⊤ ⊤ (show ⊤ ≤ x ⁻¹ᵁ ⊤ from fun _ _ => trivial) = x.appTop := by
      exact Scheme.Hom.appLE_eq_app x (U := ⊤)
    rw [h,← Category.assoc p.appTop,← Scheme.Hom.comp_appTop,rat,Scheme.Hom.id_appTop,
      Category.id_comp]
    exact Iso.inv_hom_id _
  exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom c) eq

theorem basic (hx : origin x ∈ U) (a : Γ(X,U)) :
    origin x ∉ X.basicOpen a ↔ value x hx a = 0 := by
  let b := x.appLE U ⊤ (over_open x hx) a
  have h : value x hx a = 0 ↔ b = 0 :=
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
  rw [h,← basicOpen_eq_bot_iff]
  unfold b
  rw [Scheme.basicOpen_appLE,top_inf_eq]
  constructor
  · intro bad
    apply le_bot_iff.mp
    intro y hy
    rw [Subsingleton.elim y (IsLocalRing.closedPoint k)] at hy
    exact (bad hy).elim
  · intro e hy
    have t : IsLocalRing.closedPoint k ∈ x ⁻¹ᵁ X.basicOpen a := hy
    rw [e] at t
    exact t

end RationalValue
end
end ACSP.Inversion.ProjectivePair.Cech
