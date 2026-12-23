import ACSP.HurwitzExtendedWords

/-! # First cohomology under extension of the coefficient field

The matrix of the coboundaries as well as the matrix of the relations
is obtained by applying the field embedding to each entry.
-/
namespace ACSP.Hurwitz.Extension
open Words Presentation Module groupCohomology
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {V : Rep.{0} k H} {W : Rep.{0} K H} {n : ℕ}
    (b : Basis (Fin n) k V) (c : Basis (Fin n) K W)

def boundaries {L : Type} [Field L] (U : Rep.{0} L H) : U →ₗ[L] (Gen → U) :=
  (evaluate U).comp (principal U)

def boundaryMatrix {L : Type} [Field L] {U : Rep.{0} L H} (u : Basis (Fin n) L U) :=
  LinearMap.toMatrix u (Pi.basis (fun _ : Gen => u)) (boundaries U)

theorem boundary_entry {L : Type} [Field L] {U : Rep.{0} L H} (u : Basis (Fin n) L U)
    (g : Gen) (i j : Fin n) :
    boundaryMatrix u ⟨g,i⟩ j = u.repr (U.ρ (PresentedGroup.of g) (u j) - u j) i := by
  rw [boundaryMatrix,LinearMap.toMatrix_apply,Pi.basis_repr]
  rfl

theorem boundary_rank {L : Type} [Field L] {U : Rep.{0} L H} (u : Basis (Fin n) L U) :
    (boundaryMatrix u).rank = finrank L (boundaries U).range := by
  rw [boundaryMatrix,Matrix.rank_eq_finrank_range_toLin _ (Pi.basis (fun _ : Gen => u)) u,
    Matrix.toLin_toMatrix]

theorem extended_free (h : Compatible b c)
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0) :
    ∀ x : W, W.ρ A x = x → W.ρ B x = x → x = 0 := by
  let : FiniteDimensional K W := Module.Finite.of_basis c
  have eq : boundaryMatrix c = (boundaryMatrix b).map (algebraMap k K) := by
    ext ⟨g,i⟩ j
    rw [Matrix.map_apply,boundary_entry,boundary_entry,← coordinate b c,map_sub (embed b c),h g,basis_vector]
  have inj : Function.Injective (boundaries V) :=
    fun _ _ e => cob_injective V free (Subtype.ext e)
  have e := (boundaries W).finrank_range_add_finrank_ker
  rw [← boundary_rank c,eq,rank_extension,boundary_rank,LinearMap.finrank_range_of_inj inj,
    finrank_eq_card_basis b,finrank_eq_card_basis c] at e
  have zero : (boundaries W).ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro x ha hb
  suffices x ∈ (boundaries W).ker by rwa [zero,Submodule.mem_bot] at this
  rw [LinearMap.mem_ker]
  funext g
  cases g
  · exact sub_eq_zero.mpr ha
  exact sub_eq_zero.mpr hb

theorem h1 (h : Compatible b c)
    (free : ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0) :
    finrank K (H1 W) = finrank k (H1 V) := by
  have e := rank_formula W c (extended_free b c h free)
  rw [rank b c h] at e
  exact Nat.add_right_cancel (e.trans (rank_formula V b free).symm)

end
end ACSP.Hurwitz.Extension
