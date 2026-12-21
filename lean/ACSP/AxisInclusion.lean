import ACSP.AxisCoordinates

/-!
# One copy of SL₂ in the symplectic group

The homomorphism obtained from a quaternionic axis acts by the given
two by two matrix on the chosen pair and fixes every other pair.
This characterization determines the homomorphism uniquely.
-/
namespace ACSP
open Matrix Module Sp SplitUnitary
open scoped Matrix
noncomputable section
variable {I P D : Type*} [Field P] [Fintype I] [DecidableEq I]

namespace Sp
def pairAt (i : I) (v : Vec I P) : Fin 2 → P := ![v (.inl i),v (.inr i)]

def ActsOnPair (i : I) (f : SpecialLinearGroup (Fin 2) P →* GroupSp I P) : Prop :=
  ∀ g v j, pairAt j (act (f g) v) =
    if j = i then g.val *ᵥ pairAt j v else pairAt j v

theorem pair_unique {i : I} {f g : SpecialLinearGroup (Fin 2) P →* GroupSp I P}
    (hf : ActsOnPair i f) (hg : ActsOnPair i g) : f = g := by
  ext A : 1
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro l
  have h (j : I) := (hf A (Pi.single l 1) j).trans (hg A _ j).symm
  funext m
  cases m with
  | inl j => exact congrFun (h j) 0
  | inr j => exact congrFun (h j) 1

end Sp
namespace Hermitian.QuaternionModel
variable [Ring D] [StarRing D] [Algebra P D] (B : QuaternionModel P D) (d : I → Pˣ)
    (δ : D ≃ₐ[P] Two P) (adj : ∀ x, δ (star x) = adjugate (δ x))

theorem pair_row (x : I → D) (r : Fin 2) (i : I) :
    pairAt i ((B.standardRows d δ adj).rows x r) = scaledRow (d i) (δ (x i)) r := by
  change pairAt i (row δ.toRingEquiv (Pi.basisFun D I) (gramMatrix d) x r) = _
  unfold pairAt
  rw [row_left,row_right]
  rfl

def splitAxis (adj : ∀ x, δ (star x) = adjugate (δ x)) (i : I) :
    SpecialLinearGroup (Fin 2) P →* GroupSp I P :=
  (B.standardRows d δ adj).equiv.symm.toMonoidHom.comp
    ((B.axis d i).comp (pairEquiv δ.toRingEquiv adj (d i)).symm.toMonoidHom)

theorem splitAxis_eq (i : I) (g : SpecialLinearGroup (Fin 2) P) :
    (B.standardRows d δ adj).equiv (B.splitAxis d δ adj i g) =
      B.axis d i ((pairEquiv δ.toRingEquiv adj (d i)).symm g) :=
  MulEquiv.apply_symm_apply _ _

theorem splitAxis_pair (i : I) : ActsOnPair i (B.splitAxis d δ adj i) := by
  intro g v j
  let R := B.standardRows d δ adj
  let x := R.twice v
  have eq : R.rows x 0 = v := R.twice_row v 0
  rw [← eq,← R.action_rows]
  change pairAt j (R.rows ((R.equiv _).val x) 0) = _
  unfold R
  rw [splitAxis_eq,pair_row,pair_row,axis_apply]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,map_mul]
    have e := pair_action δ.toRingEquiv adj (d i)
      ((pairEquiv δ.toRingEquiv adj (d i)).symm g) (δ (x i)) 0
    rw [MulEquiv.apply_symm_apply] at e
    exact e.symm
  rw [ite_eq_right h,ite_eq_right h]

end Hermitian.QuaternionModel
end
end ACSP
