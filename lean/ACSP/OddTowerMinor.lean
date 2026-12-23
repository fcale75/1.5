import ACSP.UniformLine
import ACSP.SliceModel

/-! # Detecting a nonzero minor with a compact set of shears

At scale s the row tests determine every matrix entry modulo sO.
A fixed nonzero minor therefore remains nonzero on all matching
characters once s is sufficiently small. -/
namespace ACSP.Sp.PlaneTest
open Matrix Shear Filter Topology
open scoped Matrix
noncomputable section
variable {P k : Type*} [Field P] [Field k] [NeZero (2 : P)]
    [TopologicalSpace P] [IsTopologicalRing P] [T2Space P]
    {ψ : P → kˣ} (A : CharacterData ψ)

omit [T2Space P] [IsTopologicalRing P] in
theorem entry {s : P} (hs : s ≠ 0) {M U : Mat P} (hM : M.IsSymm)
    (hU : U.IsSymm) (i j : Fin 3)
    (eq : ∀ u : A.O, ψ (trace (M * Shear.row i j (u.val / (2*s)))) =
      ψ (trace (U * Shear.row i j (u.val / (2*s))))) :
    ∃ z : A.O, U i j = M i j + s * z.val := by
  have mem : (U i j - M i j) / s ∈ A.O := by
    apply A.conductor
    intro u
    have e := eq u
    rw [row_trace hM,row_trace hU] at e
    apply mul_right_cancel (b := ψ (u.val / (2*s) * (2 * M i j)))
    rw [one_mul,← A.add,show (U i j - M i j) / s * u.val + u.val / (2*s) * (2 * M i j) =
      u.val / (2*s) * (2 * U i j) by have := NeZero.ne (2:P); field_simp; ring]
    exact e.symm
  exact ⟨⟨_,mem⟩,by dsimp; rw [mul_div_cancel₀ _ hs,add_sub_cancel]⟩

include A in
theorem compact_test {M : Mat P} (hM : M.IsSymm)
    (ne : M 0 0 * M 1 1 ≠ M 0 1 * M 1 0) :
    ∃ T : Set (Mat P), IsCompact T ∧ ∀ U : Mat P, U.IsSymm → U.rank ≤ 1 →
      (∀ B ∈ T, B.IsSymm → ψ (trace (M * B)) = ψ (trace (U * B))) → False := by
  let _ := A.compact
  let f := fun p : P × (Fin 3 → Fin 3 → A.O) =>
    (M 0 0 + p.1 * (p.2 0 0).val) * (M 1 1 + p.1 * (p.2 1 1).val) -
    (M 0 1 + p.1 * (p.2 0 1).val) * (M 1 0 + p.1 * (p.2 1 0).val)
  obtain ⟨m,hm⟩ := (Line.compact_limit f (by unfold f; fun_prop)
    (y := M 0 0 * M 1 1 - M 0 1 * M 1 0) (by intro x; simp [f]) A.lim
    isCompact_univ (O := {0}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds
      (sub_ne_zero.mpr ne))).exists
  let s := A.t^m
  let B := fun i j (u : A.O) => Shear.row i j (u.val / (2*s))
  refine ⟨⋃ i, ⋃ j, Set.range (B i j),isCompact_iUnion fun i =>
    isCompact_iUnion fun j => isCompact_range ?_,?_⟩
  · have e : B i j = fun u : A.O => (u.val / (2*s)) • Shear.row i j 1 := by
      funext u
      simp [B,Shear.row,smul_add,Matrix.smul_single]
    rw [e]
    simp only [div_eq_mul_inv]
    fun_prop
  intro U hU low eq
  choose z hz using fun i j => entry A (pow_ne_zero m A.nz) hM hU i j (fun u =>
    eq (B i j u) (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,⟨u,rfl⟩⟩⟩)
      (row_symmetric _ _ _))
  apply hm z (Set.mem_univ z)
  change f (A.t^m,z) = 0
  have e := minor low 0 0 1 1
  simp only [hz] at e
  exact sub_eq_zero.mpr e

end
end ACSP.Sp.PlaneTest
