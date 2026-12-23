import ACSP.DihedralTwoTori
import ACSP.DihedralDeckTranslates

/-! # The commutator pairing on the product of elliptic curves

The polarization pairs each factor with the factor indexed by τ.
The zero locus suffices, so the primitive root of unity is immaterial.
-/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "vec" => (Fin 2 → ZMod p)
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))
variable {I : Type} [Fintype I] [DecidableEq I]
    {k V T M : Type} [Field k] [AddCommGroup V] [Module k V] [Group T] [AddCommGroup M]
    {D : OddTheta p k V T M} {e : (I → Fin 2 → ZMod p) ≃+ M} {τ : Equiv.Perm I}

def area (x y : vec) := x 0 * y 1 - x 1 * y 0

def pairing (τ : Equiv.Perm I) (x y : I → vec) := ∑ i, area (x (τ i)) (y i)

def ProductPairing (D : OddTheta p k V T M) (e : (I → vec) ≃+ M)
    (τ : Equiv.Perm I) : Prop :=
  ∀ t u : T, Commute t u ↔
    pairing τ (e.symm (D.E.q t).toAdd) (e.symm (D.E.q u).toAdd) = 0

theorem test_axis (x : I → vec) (i : I) (z : vec) :
    pairing τ x (Pi.single i z) = area (x (τ i)) z := by
  rw [pairing,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp [area]
  simp

theorem separates (x : I → vec) (h : ∀ y, pairing τ x y = 0) : x = 0 := by
  funext j
  obtain ⟨i,rfl⟩ := τ.surjective j
  have ht (z : vec) := (test_axis (τ := τ) x i z).symm.trans (h _)
  funext l
  fin_cases l
  · simpa [area] using ht ![0,1]
  simpa [area] using ht ![1,0]

omit [DecidableEq I] in
theorem ProductPairing.perfect (h : ProductPairing D e τ) : D.PerfectPairing := by
  classical
  intro t ht
  apply Multiplicative.toAdd.injective
  apply e.symm.injective
  rw [toAdd_one,map_zero]
  apply separates (τ := τ)
  intro y
  obtain ⟨u,hu⟩ := D.S.onto (.ofAdd (e y))
  have eq := (h t u).mp (ht u)
  simpa [hu] using eq

namespace TwoBases
variable {b : Matrix (Fin 2) (Fin 2) ℤ_[p]} (d : TwoBases b)

theorem same_line (x y : ZMod p) : area (d.point x 0) (d.point y 0) = 0 := by
  simp [area,point,mulVec,dotProduct,Fin.sum_univ_two]
  ring

omit [DecidableEq I] in
theorem isotropic [IsAlgClosed k] (h : ProductPairing D e τ) (x y : I → ZMod p) :
    Commute (D.lift (e fun i => d.point (x i) 0)) (D.lift (e fun i => d.point (y i) 0)) := by
  rw [h]
  simp [D.over,pairing,d.same_line]

end TwoBases
end
end ACSP.Arithmetic.Dihedral.RankOne
