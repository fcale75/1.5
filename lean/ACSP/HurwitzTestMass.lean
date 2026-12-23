import ACSP.HurwitzLargeRank

/-! # Testing the missing entries on the mass at zero

Use the linear generators, with no translation. It suffices to
check the action of each word on a single vector here.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor


def largeRight : Pair := ⟨act 8 large.b,act 8 large.bi⟩

def testMass (i : ℕ) : Bool :=
  (((relations large.left largeRight).drop i).take 5).all (fun q => q.f 1 == 1)

theorem nextMass (i : ℕ) (h : testMass i = true)
    (t : ((relations large.left largeRight).drop (i+5)).all (fun q => q.f 1 == 1) = true) :
    ((relations large.left largeRight).drop i).all (fun q => q.f 1 == 1) = true := by
  rw [← List.drop_drop] at t
  unfold testMass at h
  rw [← List.take_append_drop 5 ((relations large.left largeRight).drop i),List.all_append,h,t]
  rfl

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false

private theorem mass0 : testMass 0 = true := by decide +kernel
private theorem mass5 : testMass 5 = true := by decide +kernel
private theorem mass10 : testMass 10 = true := by decide +kernel
private theorem mass15 : testMass 15 = true := by decide +kernel
private theorem mass20 : testMass 20 = true := by decide +kernel
private theorem mass25 : testMass 25 = true := by decide +kernel
private theorem mass30 : testMass 30 = true := by decide +kernel
private theorem mass35 : testMass 35 = true := by decide +kernel
private theorem mass40 : testMass 40 = true := by decide +kernel
private theorem mass45 : testMass 45 = true := by decide +kernel
private theorem mass50 : testMass 50 = true := by decide +kernel
private theorem mass55 : testMass 55 = true := by decide +kernel
private theorem mass60 : testMass 60 = true := by decide +kernel
private theorem mass65 : testMass 65 = true := by decide +kernel

theorem mass_relations :
    (relations large.left largeRight).all (fun q => q.f 1 == 1) = true := by
  change ((relations large.left largeRight).drop 0).all (fun q => q.f 1 == 1) = true
  refine nextMass 0 mass0 ?_
  refine nextMass 5 mass5 ?_
  refine nextMass 10 mass10 ?_
  refine nextMass 15 mass15 ?_
  refine nextMass 20 mass20 ?_
  refine nextMass 25 mass25 ?_
  refine nextMass 30 mass30 ?_
  refine nextMass 35 mass35 ?_
  refine nextMass 40 mass40 ?_
  refine nextMass 45 mass45 ?_
  refine nextMass 50 mass50 ?_
  refine nextMass 55 mass55 ?_
  refine nextMass 60 mass60 ?_
  refine nextMass 65 mass65 ?_
  rw [List.drop_eq_nil_of_le (by decide +kernel)]
  rfl

theorem run_mass {X : Type} {read : ℕ → X} (a b : Model read)
    (ha : a.code = large.left) (hb : b.code = largeRight) :
    ∀ p ∈ relations a.perm b.perm, p (read 1) = read 1 := by
  have p : (relations a b).map Model.perm = relations a.perm b.perm := by
    simp only [relations,Words.cusp,bracket,List.map_cons,List.map_nil,
      model_perm_mul,model_perm_inv,model_perm_pow]
  have q : (relations a b).map Model.code = relations large.left largeRight := by
    simp only [relations,Words.cusp,bracket,List.map_cons,List.map_nil,
      model_code_mul,model_code_inv,model_code_pow,ha,hb]
  rw [← p]
  have h := mass_relations
  rw [← q,List.all_eq_true] at h
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  have one : x.code.f 1 = 1 := beq_iff_eq.mp (h _ (List.mem_map_of_mem hx))
  rw [← x.forward,one]

end ACSP.Hurwitz.Machine
