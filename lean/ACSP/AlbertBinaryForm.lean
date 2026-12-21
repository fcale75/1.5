import ACSP.AlbertAxes

/-! # Representing a prescribed parameter by a split pure plane -/
namespace ACSP.Cayley.Composition
open Module
noncomputable section

variable {F V K O : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
    {M : Composition F V}


namespace Pair
variable (P : M.Pair)

def combine (s t : F) := s • P.i + t • P.j

omit [CharZero F] [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] in
theorem combine_pure (s t : F) : star (P.combine s t) = -P.combine s t := by
  rw [combine,star_add,M.scalar,M.scalar,P.pure_i,P.pure_j,smul_neg,smul_neg,neg_add]

omit [CharZero F] in
theorem combine_value (s t : F) :
    -M.norm (P.combine s t) = s^2 * P.a + t^2 * P.b := by
  apply smul_left_injective F (one_ne_zero : (1:V) ≠ 0)
  dsimp only
  rw [← M.square (P.combine_pure s t),combine,add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,M.square P.pure_i,M.square P.pure_j,P.anti,
    smul_neg,smul_smul,add_smul,pow_two,a,b,mul_assoc,mul_comm t s]
  abel

omit [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] in
theorem universal {a b : F} (na : a ≠ 0) (nb : b ≠ 0)
    {r u v : F} (hr : r^2 = -1) (hu : u^2 = a) (hv : v^2 = b) (m : F) :
    ∃ s t : F, s^2 * a + t^2 * b = m := by
  have n₁ : u ≠ 0 := by rintro rfl; simp [← hu] at na
  have n₂ : v ≠ 0 := by rintro rfl; simp [← hv] at nb
  have n₃ : r ≠ 0 := by rintro rfl; simp at hr
  refine ⟨(m+1)/(2*u),(m-1)/(2*r*v),?_⟩
  rw [← hu,← hv]
  field_simp
  linear_combination (m-1)^2 * hr

theorem represents_parameters {r u v : F} (na : P.a ≠ 0) (nb : P.b ≠ 0)
    (hr : r^2 = -1) (hu : u^2 = P.a) (hv : v^2 = P.b) (m : F) :
    ∃ s t : F, -M.norm (P.combine s t) = m := by
  obtain ⟨s,t,e⟩ := universal na nb hr hu hv m
  exact ⟨s,t,(P.combine_value s t).trans e⟩

end Pair

omit [Nontrivial V] [CharZero F] in
theorem Axes.perp (A : Axes M) (a b c d : F) :
    A.q.combine c d * A.p.combine a b = -(A.p.combine a b * A.q.combine c d) := by
  simp only [Pair.combine,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,A.ii,A.ij,A.ji,A.jj,
    smul_add,smul_neg,smul_smul,mul_comm c a,mul_comm c b,mul_comm d a,mul_comm d b]
  abel

end
end ACSP.Cayley.Composition
