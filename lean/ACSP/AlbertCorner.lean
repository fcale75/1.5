import ACSP.AlbertColumn
import ACSP.OctonionNucleus

/-! # The action of a frame stabilizer on the three octonion entries -/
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

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem off_val (i j : Fin 3) (ne : i ≠ j) (x : O) :
    (offIn i j ne x : J).val = single i j x + single j i (lower (weights d) i j x) := rfl

omit [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F] in
theorem e_val (i : Fin 3) : (e i).val = single i i 1 := by
  change single i i ((1:F) • (1:O)) = _
  rw [one_smul]

theorem twice (g : G) (x y : J) :
    g.val (twiceLeft x y) = twiceLeft (g.val x) (g.val y) := by
  change g.val ((2 : F) • jordan x y) = (2 : F) • jordan (g.val x) (g.val y)
  rw [map_smul,preserve]

theorem project (p : J) :
    twiceLeft (e 1) (twiceLeft (e 2) p) = Y (p.val 1 2) := by
  apply Subtype.ext
  rw [twiceLeft_apply,twiceLeft_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisIn,offIn,Matrix.mul_apply,Fin.sum_univ_succ,lower_entry]

theorem product (x y : O) : twiceLeft (X x) (Y y) = Z (x*y) := by
  apply Subtype.ext
  rw [twiceLeft_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [off_val] <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights,star_mul,smul_mul_assoc]

theorem reverse (y : O) : twiceLeft (X 1) (Z y) = Y y := by
  apply Subtype.ext
  rw [twiceLeft_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [off_val] <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights]

theorem unit_fixed (g : G) : g.val (e 0 + e 1 + e 2) = e 0 + e 1 + e 2 := by
  let p : J := e 0 + e 1 + e 2
  have h : p.val = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p,e_val]
  have l (x : J) : twiceLeft p x = (2:F) • x := by
    apply Subtype.ext
    rw [twiceLeft_apply,h,Matrix.one_mul,Matrix.mul_one,Submodule.coe_smul_of_tower,two_smul]
  have r (x : J) : twiceLeft x p = (2:F) • x := by
    apply Subtype.ext
    rw [twiceLeft_apply,h,Matrix.one_mul,Matrix.mul_one,Submodule.coe_smul_of_tower,two_smul]
  have a := twice g p (g.val.symm p)
  rw [l,map_smul,g.val.apply_symm_apply,r] at a
  exact smul_right_injective J (two_ne_zero : (2:F) ≠ 0) a.symm

theorem axis_fixed (g : G) (diff : g.val (e 0 - e 1) = e 0 - e 1)
    (fix : ∀ x, g.val (X x) = X x) : ∀ i, g.val (e i) = e i := by
  have sqx : sq (X 1) = e 0 + e 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sq,Submodule.coe_add,off_val,e_val] <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights]
  have a : g.val (e 0 + e 1) = e 0 + e 1 := by rw [← sqx,g.property,fix]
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

theorem on_columns (g : G) (diff : g.val (e 0 - e 1) = e 0 - e 1)
    (fix : ∀ x, g.val (X x) = X x) :
    ∃ c : O, (∀ x, g.val (Y x) = Y (x*c)) ∧ (∀ x, g.val (Z x) = Z (x*c)) ∧
      (∀ x y, (x*y)*c = x*(y*c)) := by
  have h := axis_fixed g diff fix
  let c := (g.val (Y 1)).val 1 2
  have hc : g.val (Y 1) = Y c := by
    have j : twiceLeft (e 1) (twiceLeft (e 2) (Y 1)) = Y 1 := by
      rw [project,off_val]
      simp
    have eq := congrArg g.val j
    rw [twice,twice,h,h,project] at eq
    exact eq.symm
  have b (x : O) : g.val (Z x) = Z (x*c) := by
    have t := twice g (X x) (Y 1)
    rw [product,mul_one,fix,hc,product] at t
    exact t
  have a (x : O) : g.val (Y x) = Y (x*c) := by
    rw [← reverse,twice,fix,b,reverse]
  refine ⟨c,a,b,fun x y => ?_⟩
  have t := twice g (X x) (Y y)
  rw [product,b,fix,a,product] at t
  have q := congrArg (fun p : J => p.val 0 2) t
  simpa [off_val] using q

omit [CharZero F] in
theorem column_square : sq (Y 1) = (d.val)⁻¹ • (e 1 + e 2) := by
  apply Subtype.ext
  simp only [sq,Submodule.coe_smul_of_tower,Submodule.coe_add,e_val,off_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,lower,weights]


variable [Nontrivial O] [FiniteDimensional F O] {M : Composition F O}

theorem kernel_square (dim : finrank F O = 8) (ani : ∀ x : O, x ≠ 0 → M.norm x ≠ 0)
    (g : G) (diff : g.val (e 0 - e 1) = e 0 - e 1)
    (fix : ∀ x, g.val (X x) = X x) : g * g = 1 := by
  have h := axis_fixed g diff fix
  obtain ⟨c,a,b,t⟩ := on_columns g diff fix
  have sc := Composition.right_nucleus dim ani c t
  have r (x : O) : x*c = M.re c • x := by
    conv => lhs; rw [sc,mul_smul_comm,mul_one]
  have sqc : M.re c * M.re c = 1 := by
    have q := g.property (Y 1)
    rw [a,r,map_smul,column_square,map_smul,map_add,h,h] at q
    have sqsm (u : F) (p : J) : sq (u • p) = (u*u) • sq p := by
      apply Subtype.ext
      simp only [sq,Submodule.coe_smul_of_tower,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [sqsm,column_square] at q
    have nz : (e 1 + e 2 : J) ≠ 0 := by
      intro he
      have z := congrArg (fun p : J => p.val 1 1) he
      simp [e_val] at z
    apply smul_left_injective F (smul_ne_zero (inv_ne_zero d.ne_zero) nz)
    dsimp only
    rw [one_smul]
    exact q.symm
  have ax (i : Fin 3) (u : F) : g.val (axisIn i u) = axisIn i u := by
    have hx : (axisIn i u : J) = u • e i := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [hx,map_smul,h]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro p
  change g.val (g.val p) = p
  have de := LinearMap.congr_fun (decompose (h := weights d) (S := S) M) p
  rw [LinearMap.id_apply] at de
  rw [de]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,map_add,ax,fix,a,b,r,smul_smul,sqc,one_smul]

end
end ACSP.Cayley.Double.Corner
