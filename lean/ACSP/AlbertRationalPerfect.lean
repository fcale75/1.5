import ACSP.AlbertGenerators
import ACSP.AlbertColumnUnits
import ACSP.AlbertDiagonalPlane
import ACSP.AlbertFiveFixed

/-! # Perfectness of the rational Albert group over a totally real field

After the reduction by quaternionic planes, a stabilizer element agrees on
generators with a diagonal isometry of a single quaternionic plane.
-/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [NumberField F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "X" => (offIn 0 1 (by decide) : O →ₗ[F] J)
local notation "Y" => (offIn 1 2 (by decide) : O →ₗ[F] J)
local notation "Z" => (offIn 0 2 (by decide) : O →ₗ[F] J)


open Hermitian
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (C : Coordinates F D O) (B : QuaternionModel F D)
local notation "p" => second C


variable [Nontrivial O] (M : Composition F O)

theorem five_stabilizer (ani : ∀ x : O, x ≠ 0 → M.norm x ≠ 0)
    (g : G) (h : ∀ x ∈ five C, g.val (block d S x) = block d S x) :
    ∃ u, g = C.subgroup B d S u := by
  have nc := parameter_nonzero C M ani
  have diff : g.val (e 0 - e 1) = e 0 - e 1 := by
    have mem : ((1,0) : F × O) ∈ five C := by
      change (C.pair 0).1 = 0
      rw [map_zero]; rfl
    simpa [block_eq] using h (1,0) mem
  have fix (x : D) : g.val (X (p x)) = X (p x) := by
    have mem : ((0,p x) : F × O) ∈ five C := by
      change (C.pair (p x)).1 = 0
      rw [pair_second]
    simpa [block_eq] using h (0,p x) mem
  obtain ⟨⟨a,ya⟩,⟨b,zb⟩⟩ := columns_in_plane C B nc g fix diff
  have ha := column_unit C g diff 1 (by decide) a ya
  have hb := column_unit C g diff 0 (by decide) b zb
  obtain ⟨u,ud,ux,uy,uz⟩ := diagonal_on_generators (d := d) (S := S) C B a b ha hb
  let t := C.subgroup B d S u
  have same (x : J) (eq : g.val x = t.val x) : (t⁻¹*g).val x = x := by
    change t.val.symm (g.val x) = x
    rw [eq,t.val.symm_apply_apply]
  refine ⟨u,?_⟩
  exact (inv_mul_eq_one.mp (generators C M nc (t⁻¹*g)
    (same _ (diff.trans ud.symm)) (fun x => same _ ((fix x).trans (ux x).symm))
    (same _ (ya.trans uy.symm)) (same _ (zb.trans uz.symm)))).symm

open scoped Quaternion
variable [NumberField.IsTotallyReal F] [FiniteDimensional F O]
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x))

set_option maxHeartbeats 1500000 in
include pos in
theorem rational_perfect (dim : finrank F O = 8)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val) : Group.IsPerfect G := by
  have ani (x) (n : x ≠ 0) : M.norm x ≠ 0 := (map_ne_zero ξ).mp (pos ξ x n).ne'
  obtain ⟨P,a,b,_,_⟩ := Composition.containing_pair dim ani 0 0
  obtain ⟨C,_,_⟩ := P.doubling dim (Composition.trace_regular ani) a b
  have := division M ξ pos C
  let _ := P.divisionRing
  have hd : P.model.definite := by
    intro ν
    have hneg (y : O) (n : -M.norm y ≠ 0) : ν (-M.norm y) < 0 := by
      rw [map_neg]
      apply neg_neg_of_pos
      apply pos ν y
      intro hy
      apply n
      rw [hy,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,neg_zero]
    exact ⟨hneg P.i a,hneg P.j b⟩

  constructor
  rw [← Abelianization.ker_of]
  refine top_unique fun g _ => MonoidHom.mem_ker.mpr ?_
  refine reduce_five C P.model hd M ξ pos dim neg other Abelianization.of ?_ g
  intro k hk
  obtain ⟨u,rfl⟩ := five_stabilizer C P.model M ani k hk
  exact plane_kill ξ neg other P.model hd
    (Abelianization.of.comp (C.subgroup P.model d S)) u

end
end ACSP.Cayley.Double.Corner
