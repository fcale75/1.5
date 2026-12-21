import ACSP.Transgression
import ACSP.RationalCoordinates

/-! # Computing invariant characters before choosing an orthogonal basis -/
namespace ACSP.Kernel
attribute [local instance] conjugation
noncomputable section
variable {E H G : Type*} [Group E] [Group H] [Group G]
    [TopologicalSpace E] [TopologicalSpace H] {p : E →* G} {q : H →* G}
    (e : E ≃ₜ* H) (eq : ∀ x, q (e x) = p x)

def mapKer (eq : ∀ x, q (e x) = p x) : p.ker →* q.ker where
  toFun x := ⟨e x.val,(eq _).trans (MonoidHom.mem_ker.mp x.property)⟩
  map_one' := Subtype.ext (map_one e)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)

def pullCircle (eq : ∀ x, q (e x) = p x) :
    circleCharacters H q.ker → circleCharacters E p.ker := fun f =>
  ⟨f.val ∘ mapKer e eq,fun x y => by
    simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.1.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _),by
      intro g x
      have h : mapKer e eq (g • x) = e g • mapKer e eq x := by
        apply Subtype.ext
        change e (g * x.val * g⁻¹) = e g * e x.val * (e g)⁻¹
        rw [map_mul,map_mul,map_inv]
      rw [Function.comp_apply,h,f.property.2.2]
      rfl⟩

include e eq in
theorem circle_count_eq :
    (circleCharacters E p.ker).ncard = (circleCharacters H q.ker).ncard := by
  have inv (x : H) : p (e.symm x) = q x := by rw [← eq,e.apply_symm_apply]
  refine Set.ncard_congr' ⟨pullCircle e.symm inv,pullCircle e eq,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext x
    change f.val (mapKer e.symm inv (mapKer e eq x)) = f.val x
    exact congrArg f.val (Subtype.ext (e.symm_apply_apply x.val))
  intro f
  apply Subtype.ext
  funext x
  change f.val (mapKer e eq (mapKer e.symm inv x)) = f.val x
  exact congrArg f.val (Subtype.ext (e.apply_symm_apply x.val))

end
end ACSP.Kernel

namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation
noncomputable section
variable {R S G : Type} [Group R] [Group S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (α : S ≃* R)

include cp in
theorem change_circle_count :
    (circleCharacters (GroupOf (ρ.comp α.toMonoidHom) U) (p (ρ.comp α.toMonoidHom) U).ker).ncard =
      (circleCharacters (GroupOf ρ U) (p ρ U).ker).ncard := by
  obtain ⟨e,eq⟩ := change_completion ρ U cp α
  exact circle_count_eq e eq

include cp in
theorem change_sign [Group.IsPerfect R] {M : Type*} (δ : Transgression (p ρ U) M)
    (size : Nat.card M = 2) :
    let σ := ρ.comp α.toMonoidHom
    ∃ κ : (p σ U).ker →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      Metaplectic (GroupOf σ U) κ := by
  have h := δ.count (j ρ U) (rational_dense ρ (cosetAction ρ U)) size
  rw [← change_circle_count ρ U cp α] at h
  obtain ⟨κ,c,s,_,m⟩ := invariant_sign h
  exact ⟨κ,c,s,m⟩

end
end ACSP.Arithmetic
