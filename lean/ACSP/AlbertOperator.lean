import ACSP.AlbertProduct

/-! # The Peirce operator in the local root argument -/
namespace ACSP.Cayley.Double
open Matrix Topology LocalPower
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [FiniteDimensional K O]
    [CharZero K] {d : Kˣ} {S : ScalarStar K O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

def pointSign (d : Kˣ) (S : ScalarStar K O) : space (weights d) S :=
  origin d S + origin d S - unit d S

omit [CompleteSpace K] [FiniteDimensional K O] [IsScalarTower K O O]
    [SMulCommClass K O O] [CharZero K] in
theorem sign_matrix : (pointSign d S).val = first O + first O - 1 := rfl

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem sign_moved (g : G) :
    (g.val (pointSign d S)).val = (moved g).val + (moved g).val - 1 := by
  rw [pointSign,map_sub,map_add,fixed_unit]
  rfl

omit [CompleteSpace K] [FiniteDimensional K O] in
theorem sign_square : jordan (pointSign d S) (pointSign d S) = unit d S := by
  rw [jordan_self]
  apply Subtype.ext
  change (pointSign d S).val * (pointSign d S).val = 1
  have e : first O * first O = first O := moved_sq (1 : G)
  rw [sign_matrix]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.one_mul,e]
  abel

theorem sign_apply (p : J) :
    (jordanProduct d S).mul (pointSign d S) p = twiceLeft (origin d S) p - p := by
  rw [pointSign,map_sub,map_add,_root_.sub_apply,_root_.add_apply,
    jordanProduct_apply,jordanProduct_apply,jordan_unit,← two_smul K]
  rfl

def retract (d : Kˣ) (S : ScalarStar K O) : Mat O →L[K] space (weights d) S :=
  LinearMap.toContinuousLinearMap
    ((space (weights d) S).subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (space (weights d) S).injective_subtype)).choose

omit [CharZero K] [IsScalarTower K O O] [SMulCommClass K O O] in
theorem retract_val (p : J) : retract d S p.val = p :=
  LinearMap.congr_fun ((space (weights d) S).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (space (weights d) S).injective_subtype)).choose_spec p

variable [TopologicalSpace (automorphisms (weights d) S)]
    (top : IsInducing (fun g : automorphisms (weights d) S => fun p : space (weights d) S => (g.val p).val))

include top in
omit [CompleteSpace K] [FiniteDimensional K O] [CharZero K] in
theorem albert_topology : IsInducing (fun g : G => fun p : J => g.val p) := by
  have c : Continuous (fun g : G => fun p : J => g.val p) := by
    apply continuous_pi
    intro p
    exact IsInducing.subtypeVal.continuous_iff.mpr ((continuous_apply p).comp top.continuous)
  exact IsInducing.of_comp c
    (show Continuous (fun f : J → J => fun p => (f p).val) from
      continuous_pi fun p => continuous_subtype_val.comp (continuous_apply p)) top

def albertAction : Action K (Mat O) J G where
  mat := matrixProduct K O
  jordan := jordanProduct d S
  incl := (space (weights d) S).subtypeL
  proj := retract d S
  left := retract_val
  one := rfl
  square p := by rw [jordanProduct_apply,jordan_self]; rfl
  act := (automorphisms (weights d) S).subtype
  preserve g p q := by rw [jordanProduct_apply,jordanProduct_apply]; exact preserve g p q
  topology := albert_topology top

include top in
theorem reflect_axis {s : G} (hs : IsAxis s) :
    (albertAction top).reflect (pointSign d S) = (albertAction top).operator s := by
  funext y
  change (jordanProduct d S).mul (pointSign d S) ((jordanProduct d S).mul (pointSign d S) y) +
    (jordanProduct d S).mul (pointSign d S) ((jordanProduct d S).mul (pointSign d S) y) - y =
    s.val y
  simp only [sign_apply]
  exact Subtype.ext ((signAction_val (origin d S) y).trans (hs y).symm)

end
end ACSP.Cayley.Double
