import ACSP.DihedralIntersection
import ACSP.DihedralRationalHyperplanes

/-! # Dimension of the intersection of two distinct rational hyperplanes -/
namespace ACSP.Hermitian.Trace
open Module QuaternionModel Isotropic
noncomputable section
variable {F E V : Type} [Field F] [DivisionRing E] [StarRing E] [Algebra F E]
    [AddCommGroup V] [Module E V] (B : QuaternionModel F E)
    {H : Form E V} {σ : F →+* ℝ} {u : V} {a : F}
local notation "ι" => algebraMap F E

variable {L J : Submodule E V}

def RationalSpace (H : Form E V) (σ : F →+* ℝ) (L : Submodule E V) : Prop :=
  PositiveOn H σ L ∧ 1 ≤ finrank E L ∧ finrank E L + 2 ≤ finrank E V

theorem line_space (size : 3 ≤ finrank E V) (h : PositiveOn H σ L)
    (d : finrank E L = 1) : RationalSpace H σ L := ⟨h,by omega,by omega⟩

variable [FiniteDimensional E V]

omit [StarRing E] in
theorem rank_two (l : finrank E L = 1) (j : finrank E J = 1) (ne : L ≠ J) :
    finrank E (L ⊔ J : Submodule E V) = 2 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L J
  by_contra bad
  have i : L = L ⊔ J := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have k : J = L ⊔ J := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
  exact ne (i.trans k.symm)

variable [CharZero F] (defi : B.definite) (sig : Signature H σ u a)

include defi sig in
theorem intersection_dimension (l : finrank E L = 1) (j : finrank E J = 1) (ne : L ≠ J)
    (meet : ¬ Separated H σ L J) :
    2 + finrank E (orthogonal H (L ⊔ J)) = finrank E V ∧
    ∃ v b, Signature (onSpace H (orthogonal H (L ⊔ J))) σ v b := by
  have h := perpendicular_signature B defi sig (positive_sum B defi sig meet)
  rwa [rank_two l j ne] at h

include defi sig in
omit [CharZero F] in
theorem intersection_space (size : 4 ≤ finrank E V) (l : finrank E L = 1)
    (j : finrank E J = 1) (meet : ¬ Separated H σ L J) :
    RationalSpace H σ (L ⊔ J) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L J
  have i := Submodule.finrank_mono (show L ≤ L ⊔ J from le_sup_left)
  exact ⟨positive_sum B defi sig meet,by omega,by omega⟩

end
end ACSP.Hermitian.Trace
