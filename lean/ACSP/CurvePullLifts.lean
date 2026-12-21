import ACSP.CurvePullSection

/-! # Linear pullback and the section spaces for every odd prime -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {p : ℕ}
namespace OddMap
variable (M : OddMap k p)

variable [IsAlgClosed k]

include M in
theorem pull_linear {n m : ℕ} (size : m = n * p^2) (pos : 0 < n) :
    ∃ L : Space k n →ₗ[k] Space k m, Along p L := by
  choose F zero val using M.pull_exists size pos
  have affine {x y : k} (h : (E k).toAffine.Nonsingular x y)
      (nx : x ∉ M.s.roots.toFinset) :
      ∃ a b : k, ∃ g : (E k).toAffine.Nonsingular a b, p • Point.some x y h = Point.some a b g := by
    cases e : p • Point.some x y h with
    | zero =>
      exfalso
      apply nx
      rw [Multiset.mem_toFinset,mem_roots M.nz]
      exact (M.killed h e).1
    | some a b g => exact ⟨a,b,g,rfl⟩
  let L : Space k n →ₗ[k] Space k m := {
    toFun := F
    map_add' := by
      intro z w
      apply determined M.s.roots.toFinset
      intro x nx y h
      obtain ⟨a,b,g,e⟩ := affine h nx
      rw [read_add,val _ h g e,val _ h g e,val _ h g e,read_add,mul_add]
    map_smul' := by
      intro c z
      apply determined M.s.roots.toFinset
      intro x nx y h
      obtain ⟨a,b,g,e⟩ := affine h nx
      rw [read_scale,val _ h g e,val _ h g e,read_scale,RingHom.id_apply,mul_left_comm] }
  exact ⟨L,zero⟩

end OddMap

theorem pulls (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] [hp : Fact p.Prime]
    (odd : Odd p) (n : ℕ) : Pulls k p n := by
  cases p with
  | zero => exact (hp.out.ne_zero rfl).elim
  | succ m =>
    have pos : 0 < m := Nat.lt_of_succ_lt_succ hp.out.one_lt
    exact (odd_map (k := k) pos odd).some.pull_linear (pow_add _ n 2) (pow_pos odd.pos _)

def polynomialSections (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] (odd : Odd p) : CurveSections k p :=
  translatedSections odd (pulls k odd)

end
end ACSP.Inversion.HamiltonCurve.Pole
