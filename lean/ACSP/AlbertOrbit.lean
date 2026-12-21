import ACSP.AlbertTrace
import ACSP.LocalAlbert

/-! # The orbit of the first point and its Peirce symmetries -/
namespace ACSP.Cayley.Double
open Matrix
noncomputable section

variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    {h : Fin 3 → Fˣ} {S : ScalarStar F O}
local notation "J" => space h S

open Coordinates
variable [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]

def signAction (p x : J) : J :=
  let f := fun y => twiceLeft p y - y
  f (f x) + f (f x) - x

theorem signAction_val (p x : J) : (signAction p x).val = symmetry p.val x.val := by
  simp only [signAction,Submodule.coe_sub,Submodule.coe_add,twiceLeft_apply,symmetry,Coordinates.peirce]

theorem signAction_map (g : automorphisms h S) (p x : J) :
    g.val (signAction p x) = signAction (g.val p) (g.val x) := by
  have act (a b : J) : g.val (twiceLeft a b) = twiceLeft (g.val a) (g.val b) := by
    change g.val ((2 : F) • jordan a b) = (2 : F) • jordan (g.val a) (g.val b)
    rw [map_smul,preserve]
  simp only [signAction,map_sub,map_add,act]

variable {d : Fˣ}
local notation "G" => automorphisms (weights d) S

def origin (d : Fˣ) (S : ScalarStar F O) : space (weights d) S :=
  ⟨Double.first O,by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Double.first]⟩

def moved (g : G) := g.val (origin d S)

omit [CharZero F] in
theorem moved_sq (g : G) : (moved g).val * (moved g).val = (moved g).val := by
  have e : sq (origin d S) = origin d S := by
    apply Subtype.ext
    change Double.first O * Double.first O = Double.first O
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Double.first,Matrix.mul_apply,Fin.sum_univ_three]
  change (sq (g.val (origin d S))).val = _
  rw [← g.property,e]
  rfl

def IsAxis (s : G) : Prop :=
  ∀ x, (s.val x).val = symmetry (Double.first O) x.val

theorem conjugate_axis {s : G} (hs : IsAxis s) (g : G) (x : space (weights d) S) :
    ((g*s*g⁻¹).val x).val = symmetry (moved g).val x.val := by
  have eq (y : space (weights d) S) : s.val y = signAction (origin d S) y :=
    Subtype.ext ((hs y).trans (signAction_val (origin d S) y).symm)
  change (g.val (s.val (g.val.symm x))).val = _
  rw [eq,signAction_map,g.val.apply_symm_apply,signAction_val]
  rfl

variable [Nontrivial O] [FiniteDimensional F O] (M : Composition F O)

theorem moved_trace (g : G) :
    let p := (moved g).val
    M.re (p 0 0) + M.re (p 1 1) + M.re (p 2 2) = 1 := by
  have a : M.re 1 = 1 := by simpa using Entries.scalar_re M 1
  have b : M.re 0 = 0 := by simpa using Entries.scalar_re M 0
  apply (trace_preserved M g (origin d S)).trans
  simp [origin,Double.first,a,b]

end
end ACSP.Cayley.Double
