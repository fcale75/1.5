import ACSP.AlbertLocalSummand

/-! # The two column images for a quaternion subalgebra with nonzero parameters -/
namespace ACSP.Cayley.Double.Corner.Local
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
variable {D : Type} [Ring D] [StarRing D] [Algebra F D]
    (C : Coordinates F D O) (B : QuaternionModel F D)
local notation "p" => second C

variable (ha : B.a ≠ 0) (hb : B.b ≠ 0) (nc : C.c ≠ 0)

include ha hb nc in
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
  obtain ⟨a,ha⟩ := detect_first C B ha hb nc u rel
  exact ⟨a,by rw [im,ha]⟩

include ha hb nc in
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
    refine first_image C B ha hb nc g fix Y ?_ ?_ _ eq.symm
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
  refine first_image C B ha hb nc g fix Z ?_ ?_ _ eq.symm
  · intro x y he
    simpa [off_val] using congrArg (fun t : J => t.val 0 2) he
  · intro x y u
    rw [reverse_product,product,second_conj,neg_mul,mul_neg,map_neg]

variable [Nontrivial O] (M : Composition F O)

include M in
theorem generators (nc : C.c ≠ 0) (g : G)
    (diff : g.val (e 0 - e 1) = e 0 - e 1) (fix : ∀ a, g.val (X (p a)) = X (p a))
    (fy : g.val (Y 1) = Y 1) (fz : g.val (Z 1) = Z 1) : g = 1 := by
  have step (x y : O) (fx : g.val (X x) = X x) (hy : g.val (Y y) = Y y) :
      g.val (Z (x*y)) = Z (x*y) := by rw [← product,twice,fx,hy]
  have back (a : D) (z : O) (hz : g.val (Z z) = Z z) :
      g.val (Y (p a * z)) = Y (p a * z) := by
    have h := twice g (X (p a)) (Z z)
    rw [fix,hz,reverse_product,second_conj,neg_mul,map_neg,map_neg,neg_inj] at h
    exact h
  have zp (a : D) : g.val (Z (p a)) = Z (p a) := by simpa using step _ _ (fix a) fy
  have yp (a : D) : g.val (Y (p a)) = Y (p a) := by simpa using back a _ fz
  have decomp (x : O) : x = p (C.c⁻¹ • (C.pair x).1) * p 1 + p (C.pair x).2 := by
    rw [second_product,star_one,one_mul,smul_inv_smul₀ nc]
    apply C.pair.injective
    simp [map_add,C.pair_incl,pair_second]
  have zz (x : O) : g.val (Z x) = Z x := by
    rw [decomp x,map_add,map_add,step _ _ (fix _) (yp 1),zp]
  have yy (x : O) : g.val (Y x) = Y x := by
    rw [decomp x,map_add,map_add,back _ _ (zp 1),yp]
  have xx (x : O) : g.val (X x) = X x := by
    have t := twice g (Z x) (Y 1)
    rw [zz,fy,cross_column,map_smul] at t
    exact smul_right_injective J (inv_ne_zero d.ne_zero) t
  have ax (i : Fin 3) (a : F) : g.val (axisIn i a) = axisIn i a := by
    have h : (axisIn i a : J) = a • e i := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [h,map_smul,diff_axes g diff]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro u
  change g.val u = u
  have de := LinearMap.congr_fun (decompose (h := weights d) (S := S) M) u
  rw [LinearMap.id_apply] at de
  rw [de]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,ax,xx,yy,zz]

end
end ACSP.Cayley.Double.Corner.Local
