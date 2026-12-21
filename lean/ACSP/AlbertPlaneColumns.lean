import ACSP.AlbertDoubleProduct

/-! # The last two entries of an automorphism fixing the second summand -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "X" => (offIn 0 1 (by decide) : O →ₗ[F] J)
local notation "Y" => (offIn 1 2 (by decide) : O →ₗ[F] J)
local notation "Z" => (offIn 0 2 (by decide) : O →ₗ[F] J)


open Hermitian
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    (C : Coordinates F D O) (B : QuaternionModel F D)
local notation "p" => second C

theorem reverse_product (x y : O) : twiceLeft (X x) (Z y) = Y (star x * y) := by
  apply Subtype.ext
  rw [twiceLeft_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [off_val] <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights,star_mul,smul_mul_assoc]


theorem diff_axes (g : G) (diff : g.val (e 0 - e 1) = e 0 - e 1) :
    ∀ i, g.val (e i) = e i := by
  have sqx : sq (e 0 - e 1) = e 0 + e 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sq,Submodule.coe_add,Submodule.coe_sub,e_val] <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ]
  have a : g.val (e 0 + e 1) = e 0 + e 1 := by rw [← sqx,g.property,diff]
  have b := unit_fixed g
  rw [map_add,a] at b
  have f : g.val (e 0) = e 0 := by
    apply smul_right_injective J (two_ne_zero : (2:F) ≠ 0)
    dsimp only
    rw [← map_smul,two_smul,show e 0 + e 0 = (e 0 + e 1) + (e 0 - e 1) by abel,
      map_add,a,diff]
  rw [map_add,f] at a
  intro i
  fin_cases i
  · exact f
  · exact add_left_cancel a
  · exact add_left_cancel b


variable (nc : C.c ≠ 0)

include B nc in
theorem first_image (g : G) (fix : ∀ x : D, g.val (X (p x)) = X (p x))
    (L : O →ₗ[F] J) (inj : Function.Injective L)
    (prod : ∀ x y u, twiceLeft (X (p x)) (twiceLeft (X (p y)) (L u)) =
      - L (p x * (p y * u))) (u : O) (im : g.val (L 1) = L u) :
    ∃ a : D, g.val (L 1) = L (C.incl a) := by
  have eq (x y : D) : g.val (L (p x * p y)) = L (p x * (p y * u)) := by
    have h := congrArg g.val (prod x y 1)
    rw [twice,twice,fix,fix,im,prod,mul_one,map_neg,neg_inj] at h
    exact h.symm
  have rel (x y : D) : p x * (p y * u) = p (star y * x) * (p 1 * u) := by
    apply inj
    rw [← eq,← eq,second_product,second_product,star_one,one_mul]
  obtain ⟨a,ha⟩ := detect_first C B nc u rel
  exact ⟨a,by rw [im,ha]⟩

include B nc in
theorem columns_in_plane (g : G) (fix : ∀ x : D, g.val (X (p x)) = X (p x))
    (diff : g.val (e 0 - e 1) = e 0 - e 1) :
    (∃ a : D, g.val (Y 1) = Y (C.incl a)) ∧ (∃ b : D, g.val (Z 1) = Z (C.incl b)) := by
  have h := diff_axes g diff
  constructor
  · have j : twiceLeft (e 1) (twiceLeft (e 2) (Y 1)) = Y 1 := by
      rw [project,off_val]
      simp
    have eq := congrArg g.val j
    rw [twice,twice,h,h,project] at eq
    refine first_image C B nc g fix Y ?_ ?_ _ eq.symm
    · intro x y he
      simpa [off_val] using congrArg (fun t : J => t.val 1 2) he
    · intro x y u
      rw [product,reverse_product,second_conj,neg_mul,map_neg]
  have proj (t : J) : twiceLeft (e 0) (twiceLeft (e 2) t) = Z (t.val 0 2) := by
    apply Subtype.ext
    rw [twiceLeft_apply,twiceLeft_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisIn,offIn,Matrix.mul_apply,Fin.sum_univ_succ,lower_entry]
  have j : twiceLeft (e 0) (twiceLeft (e 2) (Z 1)) = Z 1 := by
    rw [proj,off_val]
    simp
  have eq := congrArg g.val j
  rw [twice,twice,h,h,proj] at eq
  refine first_image C B nc g fix Z ?_ ?_ _ eq.symm
  · intro x y he
    simpa [off_val] using congrArg (fun t : J => t.val 0 2) he
  · intro x y u
    rw [reverse_product,product,second_conj,neg_mul,mul_neg,map_neg]

end
end ACSP.Cayley.Double.Corner
