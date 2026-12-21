import ACSP.ThetaCechDegrees

/-! # The level spaces have positive dimension

Every finite group scheme has an identity point, so its coordinate
algebra is nonzero. Riemann–Roch then rules out dimension zero. -/
namespace ACSP.Inversion
open AlgebraicGeometry CategoryTheory MonObj ACSP.TwoLines.FiniteKernel
open ACSP.Arithmetic.HamiltonSplit ProjectivePair.Cech
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [GrpObj Y] {φ : X ⟶ Y}
    {L : X.left.Modules} {G : CechData X L}

theorem FinitePolarizationRanks.positive (r : FinitePolarizationRanks φ G) (j : OddIndex) :
    0 < Module.finrank k (OddCohomology.H G.cover L j) := by
  obtain ⟨_,T,_,_,_,_,_,_,rr⟩ := r j
  obtain ⟨R,_,_,_,⟨e⟩⟩ := coordinates (H := T)
  let p : R →ₐ[k] k := (points e k).symm (1 : base k k ⟶ T)
  have : Nontrivial R := domain_nontrivial p (map_zero _) (map_one _)
  have pos : 0 < Module.finrank k R := Module.finrank_pos
  rw [← rr R ⟨e⟩] at pos
  exact Nat.pos_of_ne_zero (fun z => by rw [z] at pos; exact (Nat.lt_irrefl 0) pos)

end
end ACSP.Inversion
