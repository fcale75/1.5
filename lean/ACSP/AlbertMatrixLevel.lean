import ACSP.AlbertMatrixEntries
import ACSP.LocalStabilizer

/-! # The compact open stabilizer of the coordinate lattice -/
namespace ACSP.Cayley.Double
open Matrix Module Topology
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
variable {K O I : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] {d : Kˣ} {S : ScalarStar K O}
    [Fintype I] [DecidableEq I] (b : Basis I K (space (weights d) S))
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

namespace LocalAlbert
attribute [local instance] LocalAlbert.group
local notation "Idx" => Bool × I × I


variable (R : Subring K)

omit [CompleteSpace K] [CharZero K] [FiniteDimensional K O] in
theorem integral_product {g h : G} (x : ∀ i j, mat b g i j ∈ R)
    (y : ∀ i j, mat b h i j ∈ R) (i j : I) : mat b (g*h) i j ∈ R := by
  rw [map_mul,Matrix.mul_apply]
  exact R.sum_mem fun k _ => R.mul_mem (x i k) (y k j)

def level (op : IsOpen (R : Set K)) : OpenSubgroup G where
  carrier := {g | ∀ i, entries b g i ∈ R}
  one_mem' := by
    rintro ⟨t,i,j⟩
    simp only [entries,inv_one,ite_self,map_one,Matrix.one_apply]
    split
    · exact R.one_mem
    exact R.zero_mem
  mul_mem' := by
    rintro g h x y ⟨t,i,j⟩
    cases t
    · exact integral_product b R (g := g) (h := h) (fun i j => x (false,i,j))
        (fun i j => y (false,i,j)) i j
    change mat b (g*h)⁻¹ i j ∈ R
    rw [_root_.mul_inv_rev]
    exact integral_product b R (fun i j => y (true,i,j)) (fun i j => x (true,i,j)) i j
  inv_mem' := by
    rintro g x ⟨t,i,j⟩
    cases t
    · exact x (true,i,j)
    change mat b g⁻¹⁻¹ i j ∈ R
    rw [inv_inv]
    exact x (false,i,j)
  isOpen' := (Arithmetic.LocalIsometry.vectors_open (I := Idx) (R : Set K) op).preimage
    (entries_embedding b).continuous

theorem level_compact (op : IsOpen (R : Set K)) (cp : IsCompact (R : Set K)) :
    CompactSpace (level b R op) :=
  isCompact_iff_compactSpace.mp ((entries_closed b).isCompact_preimage
    (Arithmetic.LocalIsometry.vectors_compact (I := Idx) (R : Set K) cp))

include b in
omit [CharZero K] in
theorem disconnected [TotallyDisconnectedSpace K] : TotallyDisconnectedSpace G where
  isTotallyDisconnected_univ := isTotallyDisconnected_of_image
    (entries_embedding b).continuous.continuousOn (entries_embedding b).injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end LocalAlbert
end
end ACSP.Cayley.Double
