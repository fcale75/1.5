import ACSP.ToralLocalization
import ACSP.NormalizedComparison

/-! # Reversing reciprocity on the split torus

Changing reciprocity inverts every character of the dual torus.
It exchanges opposite roots and preserves the hypotheses used for vanishing.
-/
namespace ACSP.Picard.Sim
open Matrix LocalInertia
open scoped Matrix
noncomputable section
variable {t : ℕ} [Fact t.Prime] {k I : Type} [Field k]
local notation "T" => Torus ℚ_[t] I

def inverseTranspose : GL (Fin 3) k →* GL (Fin 3) k where
  toFun g := ⟨(g⁻¹).valᵀ,g.valᵀ,by rw [← transpose_mul,Units.mul_inv,transpose_one],
    by rw [← transpose_mul,Units.inv_mul,transpose_one]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [transpose_mul])

def dualGroup : GroupAt k I →* GroupAt k I where
  toFun g := (g.1⁻¹,fun i => inverseTranspose (g.2 i))
  map_one' := Prod.ext (inv_one) (funext fun _ => map_one inverseTranspose)
  map_mul' _ _ := Prod.ext (mul_inv _ _) (funext fun _ => map_mul inverseTranspose _ _)

theorem dual_diag (d : Torus k I) : dualGroup (diag d) = diag d⁻¹ := by
  refine Prod.ext rfl ?_
  funext i
  apply Units.ext
  change ((diagGL (d.2 i))⁻¹).valᵀ = (diagGL (d.2 i)⁻¹).val
  rw [← map_inv,diagGL_val,diagonal_transpose]

theorem dual_toral (η : (T) →* kˣ) :
    dualGroup.comp (toralImage η) = toralImage η⁻¹ := by
  apply MonoidHom.ext
  intro w
  exact dual_diag (torusParameter η w)

theorem DualRoot.inverse {α : Torus k I →* kˣ} (h : DualRoot α) : DualRoot α⁻¹ := by
  obtain ⟨ne,c,X,nz,e⟩ := h
  have nzα : α⁻¹ ≠ 1 := by
    intro h
    exact ne (MonoidHom.ext fun a => inv_eq_one.mp (DFunLike.congr_fun h a))
  refine ⟨nzα,c,fun i => (X i)ᵀ,?_,fun a => ?_⟩
  · intro eq
    apply nz
    have zero := congrArg Prod.fst eq
    refine Prod.ext zero ?_
    funext i
    have ht : (X i)ᵀ = 0 := congrFun (congrArg Prod.snd eq) i
    exact transpose_injective (ht.trans transpose_zero.symm)
  have r := e a⁻¹
  rw [map_inv] at r
  have fst := congrArg Prod.fst r
  refine Prod.ext fst ?_
  funext i
  have eq := congrArg Matrix.transpose (congrFun (congrArg Prod.snd r) i)
  change (((diagGL (a.2 i)⁻¹).val * X i * ((diagGL (a.2 i)⁻¹)⁻¹).val)ᵀ) =
    (((α a)⁻¹).val • X i)ᵀ at eq
  change (diagGL (a.2 i)).val * (X i)ᵀ * ((diagGL (a.2 i))⁻¹).val =
    ((α a)⁻¹).val • (X i)ᵀ
  rw [map_inv,inv_inv,transpose_mul,transpose_mul,transpose_smul,← mul_assoc] at eq
  simpa only [← map_inv,diagGL_val,diagonal_transpose] using eq

theorem GenericRegular.inverse {η : (T) →* kˣ} (h : GenericRegular η) :
    GenericRegular η⁻¹ := by
  refine ⟨h.1.inv,h.2.1.inv,?_,?_⟩
  · intro g hg e
    exact h.2.2.1 g hg (fun a b eq => inv_injective (e a b eq))
  intro α hα
  have eq : α.comp (torusParameter η⁻¹) = (α⁻¹).comp (torusParameter η) :=
    MonoidHom.ext fun w => map_inv α (torusParameter η w)
  rw [eq]
  exact h.2.2.2 _ hα.inverse

theorem wild_inverse {η : (T) →* kˣ}
    (h : ∃ w ∈ weilWild t, torusParameter η w ≠ 1) :
    ∃ w ∈ weilWild t, torusParameter η⁻¹ w ≠ 1 := by
  obtain ⟨w,hw,n⟩ := h
  exact ⟨w,hw,inv_ne_one.mpr n⟩

end
end ACSP.Picard.Sim
