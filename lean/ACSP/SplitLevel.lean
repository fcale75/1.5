import ACSP.StandardLevel
import ACSP.DepthCharacter
import ACSP.Position

/-!
# One inclusion of the full split group at every level

Fix the coordinates of the split unitary group before choosing a level
or a frequency. Any independent changes of basis in GL₃ act by
conjugation on the SL₃ factors. Restricting the resulting inclusion
to the principal level gives precisely the map in the shear argument.
-/
namespace ACSP.Depth
open Matrix Sp Shear Detection Topology
open scoped Matrix
noncomputable section

variable {P I G : Type*} [Field P] [Group G]
abbrev Split (P I : Type*) [Field P] := I → SpecialLinearGroup (Fin 3) P

variable (O : Subring P) (t n : ℕ) (Y : I → Mat P)

def changeSL (A : GL (Fin 3) P) : SpecialLinearGroup (Fin 3) P →* SpecialLinearGroup (Fin 3) P where
  toFun x := ⟨A.val * x.val * (A⁻¹).val,by
    rw [det_mul,det_mul,x.property,mul_one,← det_mul,Units.mul_inv,det_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := by
    apply Subtype.ext
    change A.val * (x.val*y.val) * (A⁻¹).val =
      A.val * x.val * (A⁻¹).val * (A.val * y.val * (A⁻¹).val)
    simp only [mul_assoc,← mul_assoc (A⁻¹).val A.val,Units.inv_mul,one_mul]

def splitMap : Standard O I t n →* Split P I :=
  MonoidHom.mk' (fun h i => changeSL (asUnit (Y i))
    (SpecialLinearGroup.map O.subtype (h i).val)) (by
      intro a b
      funext i
      change changeSL _ (SpecialLinearGroup.map _ ((a i).val * (b i).val)) = _
      rw [map_mul,map_mul]
      rfl)

theorem split_value [TopologicalSpace P] (h : Standard O I t n) (i : I) :
    (splitMap O t n Y h i).val =
      (asUnit (Y i)).val * (standard O I t n).val i h * ((asUnit (Y i))⁻¹).val := rfl

theorem split_cont [TopologicalSpace P] [IsTopologicalRing P] : Continuous (splitMap O t n Y) := by
  apply continuous_pi
  intro i
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact (continuous_const.mul ((standard O I t n).cont i)).mul continuous_const

variable [Fintype I]

def inLevi (J : Factors P G I) (x : Split P I) : G :=
  (Finset.univ.toList.map (fun i => J.j i (levi (SpecialLinearGroup.toGL (x i))))).prod

theorem embed_eq [TopologicalSpace P] (J : Factors P G I) (h : Standard O I t n) :
    inLevi J (splitMap O t n Y h) = (standard O I t n).embed J Y h := by
  have e (i : I) : SpecialLinearGroup.toGL (splitMap O t n Y h i) =
      asUnit (Y i) * ((standard O I t n).val i).toHomUnits h * (asUnit (Y i))⁻¹ :=
    Units.ext (split_value _ _ _ _ _ _)
  unfold inLevi
  simp_rw [e]
  rfl

theorem apart_levi (J : Factors P G I) (split : I → Factor (GroupSp (Fin 3) P) G)
    (es : ∀ i, (split i).incl = J.j i) {a : G} (away : ∀ i, (split i).proj a = 1)
    (x : Split P I) : Commute a (inLevi J x) := by
  apply Commute.list_prod_right
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  rw [← es]
  exact ((split i).apart _ a (away i)).symm

end
end ACSP.Depth
