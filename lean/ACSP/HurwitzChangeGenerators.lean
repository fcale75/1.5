import ACSP.HurwitzRecovery
import Mathlib.Tactic.FinCases

/-!
# The two finite presentations define isomorphic groups

The forward map substitutes the words in A,B. Its inverse sends A to
the product of the inversion with d, and B to the triangle word.
-/
namespace ACSP.Hurwitz.Words
noncomputable section
variable {G D : Type} [Group G] [Group D]

namespace Thirteen
variable (x : Thirteen G)

def entries : Fin 13 → G := ![x.i,x.r,x.u,x.c,x.t,x.ti,x.tj,x.tk,x.ts,x.p,x.q,x.k,x.w]

def read (f : Fin 13 → G) : Thirteen G :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12⟩

omit [Group G] in
theorem entries_read (f : Fin 13 → G) : (read f).entries = f := by
  funext j
  fin_cases j <;> rfl

omit [Group G] in
theorem read_entries : read x.entries = x := rfl

def map (f : G →* D) : Thirteen D :=
  ⟨f x.i, f x.r, f x.u, f x.c, f x.t, f x.ti, f x.tj, f x.tk, f x.ts, f x.p, f x.q, f x.k, f x.w⟩

theorem map_entries (f : G →* D) (j : Fin 13) :
    f (x.entries j) = (x.map f).entries j := by
  fin_cases j <;> rfl

set_option maxHeartbeats 900000 in
theorem map_full (f : G →* D) : x.full.map f = (x.map f).full := by
  simp only [full,short,cusp,b,d,bracket,map,List.map_cons,List.map_nil,map_mul,map_inv,map_pow]

theorem map_expand (f : G →* D) (m n : G) :
    (expand m n).map f = expand (f m) (f n) := by
  simp only [expand,map,map_mul,map_inv,map_pow]

def longRels : Set (FreeGroup (Fin 13)) := {r | r ∈ (read FreeGroup.of).full}
abbrev Long := PresentedGroup longRels
def gens : Thirteen Long := read PresentedGroup.of

theorem gens_valid : gens.Valid := by
  have eq : gens.full = (read FreeGroup.of).full.map (PresentedGroup.mk longRels) :=
    ((read FreeGroup.of).map_full _).symm
  intro y hy
  rw [eq] at hy
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
  exact PresentedGroup.one_of_mem hr

theorem descend (h : x.Valid) : ∀ r ∈ longRels, FreeGroup.lift x.entries r = 1 := by
  intro r hr
  apply h
  have e : (read FreeGroup.of).map (FreeGroup.lift x.entries) = x := by
    simp only [read,map,FreeGroup.lift_apply_of]
    exact x.read_entries
  have hx := (read FreeGroup.of).map_full (FreeGroup.lift x.entries)
  rw [e] at hx
  rw [← hx]
  exact List.mem_map.mpr ⟨r,hr,rfl⟩

def compress : Long →* H :=
  PresentedGroup.toGroup ((expand A B).descend (from_pair A B holds).1)

def pair : Gen → Long := fun j => if j then gens.b else gens.a

theorem pair_relations : ∀ r ∈ rels, FreeGroup.lift pair r = 1 :=
  (satisfies gens.a gens.b (FreeGroup.lift pair) FreeGroup.lift_apply_of
    FreeGroup.lift_apply_of).mpr (gens.to_pair gens_valid)

def restore : H →* Long := PresentedGroup.toGroup pair_relations

theorem restore_a : restore A = gens.a := PresentedGroup.toGroup.of pair_relations
theorem restore_b : restore B = gens.b := PresentedGroup.toGroup.of pair_relations

theorem compress_gen (j : Fin 13) :
    compress (PresentedGroup.of j) = (expand A B).entries j :=
  PresentedGroup.toGroup.of ((expand A B).descend (from_pair A B holds).1)

theorem compress_all : gens.map compress = expand A B := by
  simp only [gens,read,map,compress_gen]
  exact (expand A B).read_entries

def presentation : Long ≃* H :=
  MonoidHom.toMulEquiv compress restore (by
    apply PresentedGroup.ext
    intro j
    change restore (compress (PresentedGroup.of j)) = PresentedGroup.of j
    rw [compress_gen,map_entries,map_expand,restore_a,restore_b,(gens.recover gens_valid).1,
      gens,entries_read]) (by
    apply PresentedGroup.ext
    intro j
    cases j
    · change compress (restore A) = A
      rw [restore_a,show compress gens.a = (gens.map compress).a by simp only [a,d,map,map_mul,map_inv],
        compress_all,(from_pair A B holds).2.1]
    · change compress (restore B) = B
      rw [restore_b,show compress gens.b = (gens.map compress).b by simp only [b,map,map_mul,map_pow],
        compress_all,(from_pair A B holds).2.2])

end Thirteen

end
end ACSP.Hurwitz.Words
