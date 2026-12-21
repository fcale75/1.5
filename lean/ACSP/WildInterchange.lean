import ACSP.GlobalLines

/-!
# A wild interchange in characteristic two

The commutator of a wild element with a local element is wild
and diagonal. Frobenius injectivity makes this commutator trivial.
An element preserving the two lines therefore commutes with an
interchange, hence is scalar and then trivial by determinant one.
-/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section

variable {G W k : Type} [Group G] [Group W] [Field k]
    {ρ : G →* GL (Fin 2) k} {B : GL (Fin 2) k}

theorem det_change (B : GL (Fin 2) k) (g : G) :
    (basisChange ρ B g).val.det = (ρ g).val.det := by
  change (B * ρ g * B⁻¹).val.det = _
  rw [Units.val_mul,det_comm,Units.val_mul,← Matrix.mul_assoc,← Units.val_mul,
    inv_mul_cancel,Units.val_one,Matrix.one_mul]

theorem power_change (B : GL (Fin 2) k) {g : G} {n : ℕ} (hp : ρ g ^ n = 1) :
    basisChange ρ B g ^ n = 1 := by
  change (MulAut.conj B (ρ g)) ^ n = _
  rw [← map_pow,hp,map_one]

variable [CharP k 2]

theorem diagonal_two_power {g : G} (diag : fixes ρ g)
    {n : ℕ} (hp : ρ g ^ (2^n) = 1) : ρ g = 1 := by
  let d (i : Fin 2) := (ρ g).val i i
  have eq : (ρ g).val = diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d,diag.1,diag.2]
  have pow := congrArg Units.val hp
  rw [Units.val_pow_eq_pow_val,eq,diagonal_pow,Units.val_one] at pow
  have one (i : Fin 2) : d i = 1 := by
    apply iterateFrobenius_inj k 2 n
    rw [map_one,iterateFrobenius_def]
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M i i) pow
    simpa only [diagonal_apply_eq,Pi.pow_apply,Matrix.one_apply_eq] using e
  apply Units.ext
  rw [eq,funext one,diagonal_one,Units.val_one]

theorem scalar_identity {g : G} (diag : fixes ρ g)
    (det : (ρ g).val.det = 1) (same : (ρ g).val 0 0 = (ρ g).val 1 1) :
    ρ g = 1 := by
  have first : (ρ g).val 0 0 = 1 := by
    apply frobenius_inj k 2
    rw [map_one]
    change (ρ g).val 0 0 ^ 2 = 1
    rw [det_fin_two,diag.1,zero_mul,sub_zero,← same,← sq] at det
    exact det
  have second := same.symm.trans first
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag.1,diag.2,first,second]

theorem fixed_commuting {g w : G} (diag : fixes ρ g) (swap : swaps ρ w)
    (det : (ρ g).val.det = 1) (comm : Commute (ρ g) (ρ w)) : ρ g = 1 := by
  have ne := GeneralLinearGroup.det_ne_zero (ρ w)
  rw [det_fin_two,swap.1,zero_mul,zero_sub,neg_ne_zero] at ne
  apply scalar_identity diag det
  apply mul_right_cancel₀ (left_ne_zero_of_mul ne)
  have e := congrArg (fun h : GL (Fin 2) k => h.val 0 1) comm.eq
  simpa only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,diag.1,zero_mul,mul_zero,
    zero_add,add_zero,mul_comm ((ρ w).val 0 1)] using e

variable [TopologicalSpace G] {ε : Quadratic G} {j : W →* G} {I : Subgroup W}

theorem Sign.wild_central (s : Sign (basisChange ρ B) ε)
    (normal : I.Normal) (power : ∀ g ∈ I, ∃ n : ℕ, ρ (j g) ^ (2^n) = 1)
    {w : W} (hw : w ∈ I) (g : W) :
    Commute (basisChange ρ B (j g)) (basisChange ρ B (j w)) := by
  let h := g*w*g⁻¹*w⁻¹
  have mem : h ∈ I := I.mul_mem (normal.conj_mem w hw g) (I.inv_mem hw)
  obtain ⟨n,hp⟩ := power h mem
  have diag := (s.diag (j h)).mp (by
    simp only [h,map_mul,map_inv]
    simp)
  have e := diagonal_two_power diag (power_change B hp)
  simp only [h,map_mul,map_inv] at e
  exact (mul_inv_eq_one.mp e |> mul_inv_eq_iff_eq_mul.mp)

theorem Sign.local_identity (s : Sign (basisChange ρ B) ε)
    (det : ∀ g, (ρ g).val.det = 1)
    (normal : I.Normal) (power : ∀ g ∈ I, ∃ n : ℕ, ρ (j g) ^ (2^n) = 1)
    {w : W} (hw : w ∈ I) (swap : ε (j w) ≠ 1)
    {g : W} (fixes : ε (j g) = 1) : basisChange ρ B (j g) = 1 :=
  fixed_commuting ((s.diag _).mp fixes) ((s.anti _).mp swap)
    ((det_change _ _).trans (det _)) (s.wild_central normal power hw g)

end
end ACSP.TwoLines
