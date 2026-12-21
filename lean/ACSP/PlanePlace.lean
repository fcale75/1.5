import ACSP.AuxiliaryTori
import ACSP.AxisInclusion

/-!
# Compatible coordinates at an auxiliary place

The negative line is numbered 0. The coordinate subgroup acts on
lines 0 and 1. The norm-one group on line 2 commutes with it.
-/
namespace ACSP.Hermitian.QuaternionModel
open Sp Matrix Module SplitUnitary Detection Auxiliary OddDivision
open scoped Matrix
noncomputable section
variable {F D P : Type*} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) [Field P]

structure Place (B : QuaternionModel F D) (P : Type*) [Field P] where
  σ : F →+* P
  r : P
  root : r^2 = σ B.a
  nr : r ≠ 0
  nb : σ B.b ≠ 0

namespace Place
variable {B} [NeZero (2:P)] (v : Place B P) (d : Fin 3 → Fˣ)

abbrev iso := B.atSplit d v.σ v.root v.nr v.nb
abbrev δ := quaternionSplitting (B.localModel v.σ) v.root v.nr v.nb
theorem adj (x : B.Local v.σ) : v.δ (star x) = adjugate (v.δ x) :=
  quaternion_adj (B.localModel v.σ) v.root v.nr v.nb x

def rational : (B.hermitian d).group →* GroupSp (Fin 3) P :=
  (v.iso d).symm.toMonoidHom.comp (B.localGroup d v.σ)

theorem rational_point [CharZero D] : v.rational d (B.basePoint d) = twoSigns P := by
  change (v.iso d).symm (B.localGroup d v.σ (B.basePoint d)) = _
  rw [atSplit_point B d v.σ v.root v.nr v.nb]
  exact MulEquiv.symm_apply_apply _ _

theorem rational_special {g : (B.hermitian d).group} (hg : g ∈ B.specialPlane d) :
    v.rational d g ∈ (specialLevi (Fin 3) P).range := by
  have h := B.plane_maps d v.σ v.root v.nr v.nb hg
  rw [← B.atSplit_special d v.σ v.root v.nr v.nb] at h
  obtain ⟨X,hX⟩ := h
  refine ⟨X,?_⟩
  exact ((v.iso d).eq_symm_apply).mpr hX

def coordinate : Subgroup (GroupSp (Fin 3) P) :=
  (MulAction.stabilizer ((Fin 3 → B.Local v.σ) ≃ₗ[B.Local v.σ] (Fin 3 → B.Local v.σ))
    (Pi.basisFun (B.Local v.σ) (Fin 3) 2)).comap
      ((B.planeAt d v.σ).group.subtype.comp (v.iso d).toMonoidHom)

theorem coordinate_mem (a : Pˣ) : levi (gramMatrix ![1,a,1]) ∈ v.coordinate d :=
  B.atSplit_coordinate d v.σ v.root v.nr v.nb a

def line : unitary (B.Local v.σ) ≃* SpecialLinearGroup (Fin 2) P :=
  pairEquiv v.δ.toRingEquiv v.adj (localDiagonal d v.σ 2)

def axisSL : SpecialLinearGroup (Fin 2) P →* GroupSp (Fin 3) P :=
  (B.localModel v.σ).splitAxis (localDiagonal d v.σ) v.δ v.adj 2

theorem axis_pair : ActsOnPair 2 (v.axisSL d) :=
  (B.localModel v.σ).splitAxis_pair (localDiagonal d v.σ) v.δ v.adj 2

theorem axis_eq (g : SpecialLinearGroup (Fin 2) P) :
    v.iso d (v.axisSL d g) =
      (B.localModel v.σ).axis (localDiagonal d v.σ) 2 ((v.line d).symm g) :=
  (B.localModel v.σ).splitAxis_eq (localDiagonal d v.σ) v.δ v.adj 2 g

theorem centralizes (g : SpecialLinearGroup (Fin 2) P) {x : GroupSp (Fin 3) P}
    (hx : x ∈ v.coordinate d) : Commute (v.axisSL d g) x := by
  apply (v.iso d).injective
  rw [map_mul,map_mul,axis_eq]
  exact ((B.localModel v.σ).axis_commute (localDiagonal d v.σ) 2 _ _ hx).eq

end Place

variable [NumberField F]
theorem places (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ∃ (t : ℕ) (_ : Fact t.Prime), n < t ∧ 3 < t ∧ ℓ ≠ t ∧ SplitAt F t ∧
      Nonempty (Parameters (AlgebraicClosure (ZMod ℓ)) t) ∧
      ∃ v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t], ∀ σ, (v σ).σ = σ.toRingHom := by
  obtain ⟨t,hp,gt,large,ne,s,params,roots⟩ := B.adapted_prime ℓ n
  choose r h nr nb using roots
  exact ⟨t,hp,gt,large,ne,s,params,fun σ => ⟨σ.toRingHom,r σ,h σ,nr σ,nb σ⟩,fun _ => rfl⟩

end
end ACSP.Hermitian.QuaternionModel
