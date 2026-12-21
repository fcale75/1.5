import ACSP.AlbertTwoEntries
import ACSP.AlbertProjector
import ACSP.AlbertLift

/-! # The symmetry in every rational affine chart acts on the Albert algebra -/
namespace ACSP.Cayley.Double
open Matrix Module
noncomputable section
variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    (M : Composition F O) {h : Fin 3 → Fˣ}

open Hermitian Coordinates

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem projector_hermitian (x : Fin 3 → O) :
    SelfAdjoint h (projector M h x) := by
  intro j k
  simp only [projector,Matrix.of_apply,M.scalar,star_mul,star_star,smul_smul]
  rw [← mul_div_assoc,← mul_div_assoc,mul_comm (h j : F)]

variable {D : Type} [Ring D] [StarRing D] [Algebra F D]
    (C : Coordinates F D O) {x : Fin 3 → O} {z : Fin 3 → D}
    (hz : ∀ j, C.incl (z j) = x j)
local notation "len" => columnLength M h x
local notation "p" => projector M h x

omit [IsScalarTower F O O] [SMulCommClass F O O] in
include hz in
theorem chart_entry (j k : Fin 3) :
    C.incl (((h k : F) / len) • (z j * star (z k))) = p j k := by
  rw [map_smul,← C.incl_mul,← C.incl_star,hz,hz]
  rfl

include hz in
theorem chart_idempotent (nl : len ≠ 0) : C.first p * C.first p = C.first p := by
  have e (j k : Fin 3) : C.first p j k = ((h k : F) / len) • (z j * star (z k)) := by
    change (C.pair (p j k)).1 = _
    rw [← chart_entry M C hz,C.pair_incl]
  have norm (i : Fin 3) : star (z i) * z i = M.norm (x i) • (1:D) := by
    have eq : C.incl (star (z i) * z i) = C.incl (M.norm (x i) • (1:D)) := by
      rw [← C.incl_mul,← C.incl_star,hz,star_order M,M.norm_eq,map_smul,C.incl_one]
    simpa only [C.pair_incl,Prod.mk.injEq,and_true] using congrArg C.pair eq
  have sum : ∑ i, ((h i : F) / len) * M.norm (x i) = 1 := by
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    exact div_self nl
  refine Matrix.ext fun j k => ?_
  rw [Matrix.mul_apply]
  calc
    _ = ∑ i, (((h i : F) / len) * M.norm (x i)) • C.first p j k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e,e,e,smul_mul_assoc,mul_smul_comm,mul_assoc,← mul_assoc (star (z i)),
        norm,smul_mul_assoc,one_mul,mul_smul_comm,smul_smul,smul_smul,smul_smul]
      congr 1
      ring
    _ = _ := by rw [← Finset.sum_smul,sum,one_smul]

variable [CharZero F] [Nontrivial O] [FiniteDimensional F O] {d : Fˣ} (S : ScalarStar F O)
local notation "H" => weights d
local notation "G" => automorphisms (weights d) S

theorem chart_symmetry (dim : finrank F O = 8) (ani : ∀ x : O, x ≠ 0 → M.norm x ≠ 0)
    (i : Fin 3) (real : x i = M.re (x i) • (1:O)) (nl : columnLength M H x ≠ 0) :
    ∃ g : G, ∀ u : space H S, (g.val u).val = symmetry (projector M H x) u.val := by
  obtain ⟨D,r,st,al,B,C,z,hz⟩ := Composition.containing_column dim ani x i real
  let q := projector M H x
  have e := chart_idempotent M C hz nl
  have form := hermitian_iff.mp ((C.split_iff).mp (projector_hermitian M (h := H) x)).1
  let a := fun j => (H j : F) * M.norm (x j) / columnLength M H x
  have diag (j) : q j j = a j • (1:O) := by
    unfold q a
    rw [projector,Matrix.of_apply,M.norm_eq,smul_smul,div_mul_eq_mul_div]
  have traceQ : tr B (C.first q) = 1 := by
    rw [C.first_trace_eq B diag,← Fin.sum_univ_three]
    unfold a
    rw [← Finset.sum_div]
    exact div_self nl
  have eq : C.join (C.first q) 0 = q :=
    C.in_plane fun j k => ⟨_,chart_entry M (h := H) C hz j k⟩
  refine ⟨C.subgroup B d S (reflect form e),fun u => ?_⟩
  exact (C.subgroup_reflection B form traceQ e u).trans (by rw [eq])

end
end ACSP.Cayley.Double
