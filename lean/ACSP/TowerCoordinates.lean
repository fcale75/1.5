import ACSP.FromCoherent
import ACSP.RationalCoordinates

/-!
# Changing rational coordinates in the tower at one place

An isomorphism of arithmetic completions over the finite adeles
identifies the inverse images of every fixed subgroup. Pullback
commutes with conjugation, and detects whether the restriction to
the congruence kernel is invariant.
-/
namespace ACSP.Arithmetic
open Kernel OddTower
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

namespace TowerCoordinates
variable {E D G k : Type} [Group E] [Group D] [Group G] [Field k]
    [TopologicalSpace E] [TopologicalSpace D] [IsTopologicalGroup E] [IsTopologicalGroup D]
    {π : E →* G} {δ : D →* G} (e : D ≃ₜ* E) (h : ∀ x, π (e x) = δ x)
    (U : Subgroup G)

def over (e : D ≃ₜ* E) (h : ∀ x, π (e x) = δ x) (U : Subgroup G) : U.comap δ ≃ₜ* U.comap π where
  toFun x := ⟨e x.val,Subgroup.mem_comap.mpr (by rw [h]; exact x.property)⟩
  invFun x := ⟨e.symm x.val,Subgroup.mem_comap.mpr (by
    rw [← h,ContinuousMulEquiv.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

variable {U} {H : Subgroup G}

theorem action (ponto : Function.Surjective π) (donto : Function.Surjective δ)
    (c : ∀ g ∈ H, ∀ u ∈ U, Commute g u) (g : H) (f : V (U.comap π) k) :
    pull k (over e h U) (act k ponto c g f) = act k donto c g (pull k (over e h U) f) := by
  obtain ⟨d,hd⟩ := donto g.val
  have mem : δ d ∈ H := hd.symm ▸ g.property
  have mem' : π (e d) ∈ H := (h d).symm ▸ mem
  apply Subtype.ext
  funext x
  change (act k ponto c g f).val (over e h U x) = (act k donto c g (pull k (over e h U) f)).val x
  conv => lhs; rw [show g = ⟨π (e d),mem'⟩ from Subtype.ext ((h d).trans hd).symm,act_eval]
  conv => rhs; rw [show g = ⟨δ d,mem⟩ from Subtype.ext hd.symm,act_eval]
  apply congrArg f.val
  apply Subtype.ext
  change (e d)⁻¹ * e x.val * e d = e (d⁻¹ * x.val * d)
  rw [map_mul,map_mul,map_inv]

theorem detects (f : V (U.comap π) k)
    (zero : project (k := k) δ U (pull k (over e h U) f) = 0) :
    project (k := k) π U f = 0 := by
  have fixed : restrict (k := k) δ U (pull k (over e h U) f) ∈ invariants D δ.ker k :=
    (Submodule.Quotient.mk_eq_zero _).mp zero
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro g
  obtain ⟨d,rfl⟩ := e.surjective g
  apply Subtype.ext
  funext x
  let y : δ.ker := ⟨e.symm x.val,by
    rw [MonoidHom.mem_ker,← h,ContinuousMulEquiv.apply_symm_apply]
    exact x.property⟩
  have a := congrArg (fun w : V δ.ker k => w.val y) (fixed d)
  change f.val (over e h U (inc δ U (d⁻¹ • y))) = f.val (over e h U (inc δ U y)) at a
  change f.val (inc π U ((e d)⁻¹ • x)) = f.val (inc π U x)
  have right : over e h U (inc δ U y) = inc π U x := Subtype.ext (e.apply_symm_apply _)
  have left : over e h U (inc δ U (d⁻¹ • y)) = inc π U ((e d)⁻¹ • x) := by
    apply Subtype.ext
    change e (d⁻¹ * e.symm x.val * (d⁻¹)⁻¹) = (e d)⁻¹ * x.val * ((e d)⁻¹)⁻¹
    rw [map_mul,map_mul,map_inv,map_inv,map_inv,ContinuousMulEquiv.apply_symm_apply]
  rwa [left,right] at a

end TowerCoordinates
end
end ACSP.Arithmetic
