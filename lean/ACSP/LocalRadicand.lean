import ACSP.ParityInput
import ACSP.SplitObstruction
import ACSP.DivisionReciprocity

/-!
# The square class at the chosen place over two

The approximation at r fixes the local square class of the
reduced norm, even though the quaternion is selected later.
Thus one fixed quadratic ring suffices for the split case.
-/
namespace ACSP.TwoLines
open IsDiscreteValuationRing
noncomputable section

variable {F Ω W H : Type} [Field F] [Field Ω] [Algebra F Ω] [Group W] [NontriviallyNormedField H]
    {ε : Quadratic Gal(Ω/F)} {j : W →* Gal(Ω/F)} {a : Fˣ}

theorem RootCharacter.rescale (root : RootCharacter ε a) (D : LocalEmbedding j H)
    (b u : H) (nz : u ≠ 0) (eq : D.base a.val = b * u^2)
    (y : D.L) (hy : y^2 = algebraMap H D.L b) :
    ∀ g : W, ε (j g) = 1 ↔ D.τ g y = y := by
  obtain ⟨x,hx,act⟩ := root.at_place D
  have sq : x^2 = (y * algebraMap H D.L u)^2 := by
    rw [hx,eq,map_mul,map_pow,mul_pow,hy]
  have n : algebraMap H D.L u ≠ 0 := (map_ne_zero _).mpr nz
  intro g
  have h : D.τ g (y * algebraMap H D.L u) = y * algebraMap H D.L u ↔ D.τ g y = y := by
    rw [map_mul,AlgEquiv.commutes,mul_left_inj' n]
  rw [act,← h]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ sq with e|e
  · rw [e]
  rw [e,map_neg,neg_inj]

variable {B X : Type} [DivisionRing B] {r : B → X}
    {nr : X → H} {x : X} {U : Set X} {β : Bˣ}

theorem local_class (ok : ACSP.Quadratic.Admissible r nr U x β) (f : ℕ)
    (D : LocalEmbedding j H) (det : D.base a.val = -((2:H)^f * nr (r β))) :
    ∃ u : H, u ≠ 0 ∧ D.base a.val = -((2:H)^f * nr x) * u^2 := by
  obtain ⟨u,ne,eq⟩ := ok.2
  exact ⟨u,ne,by rw [det,eq,neg_mul,mul_assoc]⟩

theorem RootCharacter.trivial_at (root : RootCharacter ε a)
    (ok : ACSP.Quadratic.Admissible r nr U x β) (f : ℕ)
    (D : LocalEmbedding j H) (det : D.base a.val = -((2:H)^f * nr (r β)))
    (square : IsSquare (-((2:H)^f * nr x))) : ∀ g, ε (j g) = 1 := by
  obtain ⟨u,_,eq⟩ := local_class ok f D det
  exact (root.split_iff D).mpr (by rw [eq]; exact square.mul (IsSquare.sq u))

theorem odd_radicand {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (f : ℕ) (odd : Odd (f * (addVal R 2).toNat)) :
    Odd (addVal R (-(2:R)^f)).toNat := by
  rw [← neg_one_mul,addVal_mul,addVal_eq_zero_iff.mpr (isUnit_one.neg),zero_add,
    addVal_pow,nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast]
  exact odd

end
end ACSP.TwoLines
