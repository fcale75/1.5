import ACSP.HurwitzGeneratorOrders

/-!
# The 72 relations for the cusp stabilizer

Remove the inversion generator and its three relations. The resulting
abstract group maps to the long presentation and to any realization of it.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

namespace Thirteen
variable (x : Thirteen G)

def cuspWords (v : Fin 12 → G) : List G :=
  (Thirteen.mk (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) 1).full.drop 3

theorem cusp_count (v : Fin 12 → G) : (cuspWords v).length = 72 := rfl

theorem cusp_map (v : Fin 12 → G) (f : G →* D) :
    (cuspWords v).map f = cuspWords (f ∘ v) := by
  rw [cuspWords,List.map_drop,map_full]
  rfl

def cuspRels : Set (FreeGroup (Fin 12)) := {z | z ∈ cuspWords FreeGroup.of}
abbrev Cusp := PresentedGroup cuspRels

def first (j : Fin 12) := x.entries j.castSucc

theorem cusp_relations (h : x.Valid) :
    ∀ z ∈ cuspRels, FreeGroup.lift x.first z = 1 := by
  intro z hz
  apply h
  have e : (cuspWords FreeGroup.of).map (FreeGroup.lift x.first) = x.full.drop 3 := by
    rw [cusp_map,show (FreeGroup.lift x.first) ∘ FreeGroup.of = x.first from
      funext (fun _ => FreeGroup.lift_apply_of)]
    rfl
  have a : FreeGroup.lift x.first z ∈ x.full.drop 3 :=
    e ▸ (List.mem_map.mpr ⟨z,hz,rfl⟩ : _ ∈ (cuspWords FreeGroup.of).map (FreeGroup.lift x.first))
  exact List.mem_of_mem_drop a

def cuspHom (h : x.Valid) : Cusp →* G := PresentedGroup.toGroup (x.cusp_relations h)

theorem cusp_gen (h : x.Valid) (j : Fin 12) :
    x.cuspHom h (PresentedGroup.of j) = x.first j :=
  PresentedGroup.toGroup.of (x.cusp_relations h)

def realize (h : x.Valid) : Long →* G := PresentedGroup.toGroup (x.descend h)

theorem realize_gen (h : x.Valid) (j : Fin 13) :
    x.realize h (gens.entries j) = x.entries j := by
  rw [gens,entries_read]
  exact PresentedGroup.toGroup.of (x.descend h)

theorem realize_cusp (h : x.Valid) (y : Cusp) :
    x.realize h (gens.cuspHom gens_valid y) = x.cuspHom h y := by
  suffices (x.realize h).comp (gens.cuspHom gens_valid) = x.cuspHom h by
    exact DFunLike.congr_fun this y
  apply PresentedGroup.ext
  intro j
  rw [MonoidHom.comp_apply,cusp_gen,cusp_gen,first,first,realize_gen]

theorem generate_long (S : Subgroup Long) (w : gens.w ∈ S)
    (v : ∀ j, gens.first j ∈ S) : ∀ y, y ∈ S := by
  have h : Subgroup.closure (Set.range (PresentedGroup.of : Fin 13 → Long)) ≤ S := by
    apply (Subgroup.closure_le S).mpr
    rintro _ ⟨j,rfl⟩
    change PresentedGroup.of j ∈ S
    fin_cases j
    · exact v 0
    · exact v 1
    · exact v 2
    · exact v 3
    · exact v 4
    · exact v 5
    · exact v 6
    · exact v 7
    · exact v 8
    · exact v 9
    · exact v 10
    · exact v 11
    · exact w
  rw [PresentedGroup.closure_range_of] at h
  exact fun y => h (Subgroup.mem_top y)

end Thirteen

end
end ACSP.Hurwitz.Words
