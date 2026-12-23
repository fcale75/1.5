import ACSP.HurwitzHeckeDomain

/-! Rational conjugation on the intersection descends through the central kernel. -/
namespace ACSP.Hurwitz.Hecke
open Words
noncomputable section
variable {S L Y : Type} [Group S] [Group L] [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] {V : OpenSubgroup Y}
set_option maxHeartbeats 2000000

namespace LatticeData
variable {ρ : S →* Y} (D : LatticeData ρ V L) (b : S)

def conjugateLift (l : D.dom b) : L :=
  (D.integral _ ((D.member b l.val).mp l.property)).choose

theorem lift_eq (l : D.dom b) :
    D.rational (D.conjugateLift b l) = b * D.rational l.val * b⁻¹ :=
  (D.integral _ ((D.member b l.val).mp l.property)).choose_spec

def carry : D.dom b →* L where
  toFun := D.conjugateLift b
  map_one' := by
    apply D.injective
    rw [D.lift_eq,Subgroup.coe_one,map_one,mul_one,mul_inv_cancel]
  map_mul' x y := by
    apply D.injective
    rw [map_mul,D.lift_eq,D.lift_eq,D.lift_eq,Subgroup.coe_mul,map_mul]
    group

def proj : D.dom b →* D.domain b :=
  (D.project.comp (D.dom b).subtype).codRestrict _ (fun l => ⟨_,l.property,rfl⟩)

theorem proj_surj : Function.Surjective (D.proj b) := by
  rintro ⟨_,l,hl,rfl⟩
  exact ⟨⟨l,hl⟩,rfl⟩

theorem descend : ∃ φ : D.domain b →* H,
    ∀ l : D.dom b, φ (D.proj b l) = D.project (D.carry b l) := by
  let f := D.project.comp (D.carry b)
  have ker : (D.proj b).ker ≤ f.ker := by
    intro l hl
    have h : D.project l.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hl)
    have e : D.carry b l = l.val := by
      apply D.injective
      rw [show D.rational (D.carry b l) = _ from D.lift_eq b l,
        (D.central _ h b).eq.symm,mul_inv_cancel_right]
    exact MonoidHom.mem_ker.mpr (by rw [show f l = D.project (D.carry b l) from rfl,e,h])
  refine ⟨(D.proj b).liftOfSurjective (D.proj_surj b) ⟨f,ker⟩,fun l => ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv (D.proj_surj b))
    ⟨f,ker⟩ l

end LatticeData
end
end ACSP.Hurwitz.Hecke
