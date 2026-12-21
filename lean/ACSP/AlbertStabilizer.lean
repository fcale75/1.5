import ACSP.AlbertCornerForm

/-! # The action of the stabilizer of the third diagonal idempotent -/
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

variable [Nontrivial O] (M : Composition F O)

def extract : J →ₗ[F] (F × O) := (axisOut M 0).prod (off 0 1)

theorem reconstruct (p : J) (hp : twiceLeft (e 2) p = 0)
    (tr : M.re (p.val 0 0) + M.re (p.val 1 1) + M.re (p.val 2 2) = 0) :
    block d S (extract M p) = p := by
  have zero := congrArg Subtype.val hp
  rw [twiceLeft_apply,e_val,Submodule.coe_zero] at zero
  have coord (i j : Fin 3) := congrArg (fun t : Mat O => t i j) zero
  have row (i : Fin 3) : p.val i 2 = 0 := by
    by_cases ne : i = 2
    · subst i
      apply smul_right_injective O (two_ne_zero : (2:F) ≠ 0)
      dsimp only
      rw [two_smul,smul_zero]
      simpa [Matrix.mul_apply,Fin.sum_univ_succ] using coord 2 2
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,Ne.symm ne] using coord i 2
  have col (j : Fin 3) : p.val 2 j = 0 := by rw [← lower_entry p j 2,row]; simp [lower]
  have rz : M.re 0 = 0 := by simpa using scalar_re M 0
  rw [row,rz,add_zero] at tr
  have y : p.val 1 1 = -(M.re (p.val 0 0) • (1:O)) := by
    rw [scalar_entry M p 1,eq_neg_of_add_eq_zero_right tr,neg_smul]
  apply Subtype.ext
  rw [block_val]
  change !![M.re (p.val 0 0) • (1:O),p.val 0 1,0;star (p.val 0 1),
    -(M.re (p.val 0 0) • (1:O)),0;0,0,0] = p.val
  have bot : star (p.val 0 1) = p.val 1 0 := by
    simpa [lower,weights] using lower_entry p 0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [row,col,y,bot,← scalar_entry M]

variable [FiniteDimensional F O]

def action (g : G) : Module.End F (F × O) :=
  (extract M).comp (g.val.toLinearMap.comp (block d S))

theorem action_eq (g : G) (fix : g.val (e 2) = e 2) (x : F × O) :
    g.val (block d S x) = block d S (action M g x) := by
  symm
  apply reconstruct M (g.val (block d S x))
  · rw [← fix,← twice,block_zero,map_zero]
  have tr := trace_preserved M g (block d S x)
  have rz : M.re 0 = 0 := by simpa using scalar_re M 0
  simpa [block_val,← neg_smul,scalar_re,rz] using tr

theorem action_self (g : G) (fix : g.val (e 2) = e 2) (x : F × O) :
    form M (action M g x) (action M g x) = form M x x := by
  have eq := unit_fixed g
  rw [map_add,fix] at eq
  have a := g.property (block d S x)
  rw [action_eq M g fix,block_sq M,block_sq M,map_smul,add_right_cancel eq] at a
  have nz : (e 0 + e 1 : J) ≠ 0 := by
    intro he
    have z := congrArg (fun p : J => p.val 0 0) he
    simp [e_val] at z
  exact smul_left_injective F nz a.symm

theorem action_form (g : G) (fix : g.val (e 2) = e 2) (x y : F × O) :
    form M (action M g x) (action M g y) = form M x y := by
  have h := action_self M g fix (x+y)
  simp only [map_add,LinearMap.add_apply,action_self M g fix,
    form_symm M y x,form_symm M (action M g y) (action M g x)] at h
  apply mul_left_cancel₀ (two_ne_zero : (2:F) ≠ 0)
  linear_combination h

theorem stabilizer_eighth (dim : finrank F O = 8)
    (ξ : F →+* ℝ) (pos : ∀ x : O, x ≠ 0 → 0 < ξ (M.norm x))
    {A : Type} [CommGroup A] (χ : G →* A)
    (pairs : ∀ v w, form M v v ≠ 0 → form M w w = form M v v →
      ∃ a : G, χ a ^ 4 = 1 ∧ ∀ y, a.val (block d S y) =
        block d S (Orthogonal.reflect (form M) v (Orthogonal.reflect (form M) w y)))
    (g : G) (fix : g.val (e 2) = e 2) : χ g ^ 8 = 1 := by
  refine Orthogonal.eighth (form M) (form_symm M) (form_anisotropic M ξ pos)
    (automorphisms (weights d) S).subtype (block d S) χ pairs ?_
    (action M g) (action_form M g fix) g (action_eq M g fix)
  intro a h
  change ∀ y, a.val (block d S y) = block d S y at h
  have diff : a.val (e 0 - e 1) = e 0 - e 1 := by simpa [block_eq] using h (1,0)
  have fx (x : O) : a.val (X x) = X x := by simpa [block_eq] using h (0,x)
  have ani (x) (n : x ≠ 0) : M.norm x ≠ 0 := (map_ne_zero ξ).mp (pos x n).ne'
  have k := kernel_square dim ani a diff fx
  rw [show 4 = 2*2 from rfl,pow_mul,pow_two (χ a),← map_mul,k,map_one,one_pow]

end
end ACSP.Cayley.Double.Corner
