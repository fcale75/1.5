import ACSP.DoublingCoordinates
import ACSP.CayleyPoint

/-!
# Hermitian matrices and the three skew coordinates

The quaternionic part is self-adjoint for h. The other part becomes
skew after multiplying its rows by the coefficients of h.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    {d : Fˣ}

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]

def weights (d : Fˣ) : Fin 3 → Fˣ := ![1,1,d]

def Skew (d : Fˣ) (W : Mat D) : Prop :=
  ∀ i j, (weights d i : F) • W i j = -((weights d j : F) • W j i)

theorem skew_condition (d : Fˣ) (u : Col D) : Skew d (skew (d : F) u) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weights,skew]

theorem hermitian_iff {A : Mat D} :
    SelfAdjoint (weights d) A ↔ Aᴴ * gram (D := D) (d : F) = gram (D := D) (d : F) * A := by
  have eq (i : Fin 3) : ![(1:F),1,(d:F)] i = (weights d i : F) := by
    fin_cases i <;> rfl
  constructor
  · intro h
    ext i j
    rw [mul_gram,gram_mul,conjTranspose_apply,eq,eq]
    exact (h i j).symm
  intro h i j
  have e := congrFun (congrFun h i) j
  rw [mul_gram,gram_mul,conjTranspose_apply,eq,eq] at e
  exact e.symm

namespace Coordinates
variable (C : Coordinates F D O)

def first (p : Mat O) : Mat D := Matrix.of fun i j => (C.pair (p i j)).1

def last (p : Mat O) : Mat D := Matrix.of fun i j => (C.pair (p i j)).2

theorem split_iff {p : Mat O} :
    SelfAdjoint (weights d) p ↔ SelfAdjoint (weights d) (C.first p) ∧ Skew d (C.last p) := by
  have e (i j : Fin 3) :
      ((weights d i : F) • p i j = (weights d j : F) • star (p j i)) ↔
      (weights d i : F) • C.first p i j = (weights d j : F) • star (C.first p j i) ∧
      (weights d i : F) • C.last p i j = -((weights d j : F) • C.last p j i) := by
    rw [← C.pair.injective.eq_iff,map_smul,map_smul,C.conj,Prod.mk.injEq,← smul_neg]
    rfl
  exact ⟨fun h => ⟨fun i j => ((e i j).mp (h i j)).1,fun i j => ((e i j).mp (h i j)).2⟩,
    fun h i j => (e i j).mpr ⟨h.1 i j,h.2 i j⟩⟩

theorem first_join (A W : Mat D) : C.first (C.join A W) = A := by
  ext i j
  exact congrArg Prod.fst (C.join_pair A W i j)

theorem last_join (A W : Mat D) : C.last (C.join A W) = W := by
  ext i j
  exact congrArg Prod.snd (C.join_pair A W i j)

theorem join_parts (p : Mat O) : C.join (C.first p) (C.last p) = p := by
  ext i j
  exact C.pair.symm_apply_apply _

def column (d : Fˣ) (W : Mat D) : Col D :=
  ![-star (W 2 1),star (W 2 0),star ((d : F)⁻¹ • W 0 1)]

theorem column_skew (d : Fˣ) (u : Col D) : column d (skew (d : F) u) = u := by
  funext i
  fin_cases i <;> simp [column,skew,inv_smul_smul₀ d.ne_zero]

theorem skew_column [CharZero F] {W : Mat D} (h : Skew d W) :
    skew (d : F) (column d W) = W := by
  have diag (i : Fin 3) : W i i = 0 := by
    have hz : (2 : F) • ((weights d i : F) • W i i) = 0 := by
      rw [two_smul,← eq_neg_iff_add_eq_zero]
      exact h i i
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left two_ne_zero)).resolve_left
      (weights d i).ne_zero
  have h₁ : W 1 0 = - W 0 1 := by simpa [weights] using h 1 0
  have h₂ : W 0 2 = - ((d : F) • W 2 0) := by simpa [weights] using h 0 2
  have h₃ : W 1 2 = - ((d : F) • W 2 1) := by simpa [weights] using h 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew,column,diag,h₁,h₂,h₃,smul_inv_smul₀ d.ne_zero]

def decode (d : Fˣ) (p : Mat O) : Mat D × Col D := (C.first p,column d (C.last p))

theorem decode_encode (d : Fˣ) (z : Mat D × Col D) : C.decode d (C.encode d z) = z := by
  rw [decode,encode,C.first_join,C.last_join,column_skew]

theorem encode_decode [CharZero F] {p : Mat O} (h : SelfAdjoint (weights d) p) :
    C.encode d (C.decode d p) = p := by
  change C.join (C.first p) (skew (d : F) (column d (C.last p))) = p
  rw [skew_column ((C.split_iff).mp h).2,C.join_parts]

theorem encode_iff {z : Mat D × Col D} :
    SelfAdjoint (weights d) (C.encode d z) ↔
      z.1ᴴ * gram (D := D) (d:F) = gram (D := D) (d:F) * z.1 := by
  rw [C.split_iff,encode,C.first_join,C.last_join,hermitian_iff]
  exact and_iff_left (skew_condition d _)

end Coordinates
end
end ACSP.Cayley.Double
