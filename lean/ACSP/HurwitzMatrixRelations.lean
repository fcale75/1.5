import ACSP.HurwitzArithmeticGenerators

/-!
# All 75 relations in the projective arithmetic group

Multiply the lifts first. The finite check compares each resulting
matrix with the two signs of the identity, before taking the quotient.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion
open ACSP.Hurwitz.Words

def scalarTest (g : Linear) : Bool := decide (mat g = 1 ∨ mat g = -1)

theorem next_chunk (l : List Linear) (m : ℕ)
    (h : ((l.drop m).take 3).all scalarTest = true)
    (rest : (l.drop (m+3)).all scalarTest = true) :
    (l.drop m).all scalarTest = true := by
  rw [← List.drop_drop] at rest
  have e := List.take_append_drop 3 (l.drop m)
  exact e ▸ (by rw [List.all_append,h,rest]; rfl :
    (((l.drop m).take 3) ++ (l.drop m).drop 3).all scalarTest = true)

set_option Elab.async false
set_option maxHeartbeats 2500000

theorem block0 : ((lifts.full.drop 0).take 3).all scalarTest = true := by decide +kernel

theorem block1 : ((lifts.full.drop 3).take 3).all scalarTest = true := by decide +kernel

theorem block2 : ((lifts.full.drop 6).take 3).all scalarTest = true := by decide +kernel

theorem block3 : ((lifts.full.drop 9).take 3).all scalarTest = true := by decide +kernel

theorem block4 : ((lifts.full.drop 12).take 3).all scalarTest = true := by decide +kernel

theorem block5 : ((lifts.full.drop 15).take 3).all scalarTest = true := by decide +kernel

theorem block6 : ((lifts.full.drop 18).take 3).all scalarTest = true := by decide +kernel

theorem block7 : ((lifts.full.drop 21).take 3).all scalarTest = true := by decide +kernel

theorem block8 : ((lifts.full.drop 24).take 3).all scalarTest = true := by decide +kernel

theorem block9 : ((lifts.full.drop 27).take 3).all scalarTest = true := by decide +kernel

theorem block10 : ((lifts.full.drop 30).take 3).all scalarTest = true := by decide +kernel

theorem block11 : ((lifts.full.drop 33).take 3).all scalarTest = true := by decide +kernel

theorem block12 : ((lifts.full.drop 36).take 3).all scalarTest = true := by decide +kernel

theorem block13 : ((lifts.full.drop 39).take 3).all scalarTest = true := by decide +kernel

theorem block14 : ((lifts.full.drop 42).take 3).all scalarTest = true := by decide +kernel

theorem block15 : ((lifts.full.drop 45).take 3).all scalarTest = true := by decide +kernel

theorem block16 : ((lifts.full.drop 48).take 3).all scalarTest = true := by decide +kernel

theorem block17 : ((lifts.full.drop 51).take 3).all scalarTest = true := by decide +kernel

theorem block18 : ((lifts.full.drop 54).take 3).all scalarTest = true := by decide +kernel

theorem block19 : ((lifts.full.drop 57).take 3).all scalarTest = true := by decide +kernel

theorem block20 : ((lifts.full.drop 60).take 3).all scalarTest = true := by decide +kernel

theorem block21 : ((lifts.full.drop 63).take 3).all scalarTest = true := by decide +kernel

theorem block22 : ((lifts.full.drop 66).take 3).all scalarTest = true := by decide +kernel

theorem block23 : ((lifts.full.drop 69).take 3).all scalarTest = true := by decide +kernel

theorem block24 : ((lifts.full.drop 72).take 3).all scalarTest = true := by decide +kernel

theorem scalar_relations : lifts.full.all scalarTest = true := by
  change (lifts.full.drop 0).all scalarTest = true
  apply next_chunk _ 0 block0
  apply next_chunk _ 3 block1
  apply next_chunk _ 6 block2
  apply next_chunk _ 9 block3
  apply next_chunk _ 12 block4
  apply next_chunk _ 15 block5
  apply next_chunk _ 18 block6
  apply next_chunk _ 21 block7
  apply next_chunk _ 24 block8
  apply next_chunk _ 27 block9
  apply next_chunk _ 30 block10
  apply next_chunk _ 33 block11
  apply next_chunk _ 36 block12
  apply next_chunk _ 39 block13
  apply next_chunk _ 42 block14
  apply next_chunk _ 45 block15
  apply next_chunk _ 48 block16
  apply next_chunk _ 51 block17
  apply next_chunk _ 54 block18
  apply next_chunk _ 57 block19
  apply next_chunk _ 60 block20
  apply next_chunk _ 63 block21
  apply next_chunk _ 66 block22
  apply next_chunk _ 69 block23
  apply next_chunk _ 72 block24
  rfl

theorem relations_hold : generators.Valid := by
  intro g hg
  rw [generators,← Thirteen.map_full] at hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact (project_eq_one a).mpr (of_decide_eq_true (List.all_eq_true.mp scalar_relations a ha))

def cusp : Thirteen.Cusp →* Projective := generators.cuspHom relations_hold
def realization : Thirteen.Long →* Projective := generators.realize relations_hold

theorem realize_cusp (y : Thirteen.Cusp) :
    realization (Thirteen.gens.cuspHom Thirteen.gens_valid y) = cusp y :=
  generators.realize_cusp relations_hold y

end
end ACSP.Hurwitz.Arithmetic
