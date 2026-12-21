import ACSP.SpGeneration
import ACSP.Frequency
import Mathlib.Tactic.NormNum

/-!
# Upper shears and a single lower shear

A subgroup containing every upper shear and one lower shear with
nonzero scalar parameter is already the whole group. This proves
both normal generation and the smooth fixed-vector assertion of
Lemma 4.7 in all symplectic dimensions.
-/
namespace ACSP.Sp
open Matrix Filter Topology
open scoped Matrix

variable {I P : Type*} [Fintype I] [DecidableEq I] [Field P]

def topScalar (I : Type*) [Fintype I] [DecidableEq I] (s : P) : GroupSp I P :=
  upper (s • 1) (isSymm_one.smul s)

def bottomScalar (I : Type*) [Fintype I] [DecidableEq I] (s : P) : GroupSp I P :=
  lower (s • 1) (isSymm_one.smul s)

def swap (I : Type*) [Fintype I] [DecidableEq I] (s : P) : GroupSp I P :=
  topScalar I (-s⁻¹) * bottomScalar I s * topScalar I (-s⁻¹)

theorem swap_matrix {s : P} (ns : s ≠ 0) :
    (swap I s).val = fromBlocks 0 ((-s⁻¹) • 1 : Matrix I I P) (s • 1) 0 := by
  change fromBlocks 1 ((-s⁻¹) • 1 : Matrix I I P) 0 1 *
    fromBlocks 1 0 (s • 1) 1 * fromBlocks 1 ((-s⁻¹) • 1) 0 1 = _
  rw [fromBlocks_multiply,fromBlocks_multiply]
  simp only [smul_zero,neg_zero,Matrix.mul_zero,Matrix.mul_one,
    Matrix.mul_smul,smul_smul,neg_mul,inv_mul_cancel₀ ns,mul_neg,
    mul_inv_cancel₀ ns,neg_smul,one_smul,add_neg_cancel,neg_add_cancel,zero_add,add_zero]

theorem swap_shear {s : P} (ns : s ≠ 0) (B : Matrix I I P) (sym : B.IsSymm) :
    swap I s * upper ((s⁻¹ * -s⁻¹) • B) (sym.smul _) = lower B sym * swap I s := by
  apply Subtype.ext
  change (swap I s).val * fromBlocks 1 ((s⁻¹ * -s⁻¹) • B) 0 1 =
    fromBlocks 1 0 B 1 * (swap I s).val
  have eq : s⁻¹ * -s⁻¹ * s = -s⁻¹ := by rw [mul_right_comm,inv_mul_cancel₀ ns,one_mul]
  rw [swap_matrix ns,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.one_mul,Matrix.mul_zero,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_zero,eq,zero_add,add_zero]

theorem one_lower {H : Subgroup (GroupSp I P)}
    (up : ∀ B : Matrix I I P, ∀ h : B.IsSymm, upper B h ∈ H)
    {s : P} (ns : s ≠ 0) (small : bottomScalar I s ∈ H) : H = ⊤ := by
  have u : topScalar I (-s⁻¹) ∈ H := up _ _
  have w : swap I s ∈ H := H.mul_mem (H.mul_mem u small) u
  apply generate_shears up
  intro B sym
  have e := H.mul_mem (H.mul_mem w (up _ (sym.smul (s⁻¹ * -s⁻¹)))) (H.inv_mem w)
  rwa [swap_shear ns,mul_inv_cancel_right] at e

def uppers (I P : Type*) [Fintype I] [DecidableEq I] [Field P] : Set (GroupSp I P) :=
  {g | ∃ B : Matrix I I P, ∃ sym : B.IsSymm, g = upper B sym}

theorem normal_generation :
    Subgroup.normalClosure (uppers I P) = ⊤ := by
  let H := Subgroup.normalClosure (uppers I P)
  have up (B : Matrix I I P) (h : B.IsSymm) : upper B h ∈ H :=
    Subgroup.subset_normalClosure ⟨B,h,rfl⟩
  apply generate_shears up
  intro B sym
  let w := swap I (1 : P)
  have e := (show H.Normal from Subgroup.normalClosure_normal).conj_mem _
    (up _ (sym.smul ((1 : P)⁻¹ * -(1 : P)⁻¹))) w
  unfold w at e
  rwa [swap_shear one_ne_zero,mul_inv_cancel_right] at e

theorem upper_add (B C : Matrix I I P) (hb : B.IsSymm) (hc : C.IsSymm) :
    upper (B+C) (hb.add hc) = upper B hb * upper C hc := by
  apply Subtype.ext
  change fromBlocks 1 (B+C) 0 1 = fromBlocks 1 B 0 1 * fromBlocks 1 C 0 1
  simp [fromBlocks_multiply,add_comm]

/-- In any abelian quotient, conjugation by the two Weyl elements
identifies upper shears at two different scalar multiples. -/
theorem abelian_shear {D : Type*} [CommGroup D] (φ : GroupSp I P →* D)
    {s : P} (ns : s ≠ 0) (B : Matrix I I P) (sym : B.IsSymm) :
    φ (upper ((s⁻¹ * -s⁻¹) • B) (sym.smul _)) = φ (lower B sym) := by
  have h := congrArg φ (swap_shear ns B sym)
  rw [map_mul,map_mul,mul_comm (φ (lower _ _))] at h
  exact mul_left_cancel h

theorem perfect_of_scalar {s : P} (ns : s ≠ 0) (diff : s⁻¹ * -s⁻¹ ≠ (1 : P)⁻¹ * -1⁻¹) :
    Group.IsPerfect (GroupSp I P) := by
  constructor
  apply top_unique
  rw [← normal_generation,← Abelianization.ker_of]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨B,sym,rfl⟩
  let d := s⁻¹ * -s⁻¹ - (1 : P)⁻¹ * -1⁻¹
  let C := d⁻¹ • B
  have sc : C.IsSymm := sym.smul _
  let A := ((1 : P)⁻¹ * -1⁻¹) • C
  have sa : A.IsSymm := sc.smul _
  have eq : B + A = (s⁻¹ * -s⁻¹) • C := by
    apply eq_sub_iff_add_eq.mp
    rw [show A = ((1 : P)⁻¹ * -1⁻¹) • C from rfl,← sub_smul]
    exact (smul_inv_smul₀ (sub_ne_zero.mpr diff) B).symm
  have m : upper B sym * upper A sa = upper ((s⁻¹ * -s⁻¹) • C) (sc.smul _) := by
    rw [← upper_add]
    exact Subtype.ext (congrArg (fun X => fromBlocks 1 X 0 1) eq)
  let φ : GroupSp I P →* Abelianization (GroupSp I P) := Abelianization.of
  change φ (upper B sym) = 1
  apply mul_right_cancel (b := φ (upper A sa))
  rw [one_mul,← map_mul,m,abelian_shear φ ns]
  exact (abelian_shear φ one_ne_zero C sc).symm

theorem perfect [CharZero P] : Group.IsPerfect (GroupSp I P) := by
  apply perfect_of_scalar (s := (2 : P)) (by norm_num)
  norm_num

variable [TopologicalSpace P] [IsTopologicalRing P]

theorem continuous_lower : Continuous (fun s : P => bottomScalar I s) := by
  unfold bottomScalar lower
  apply Continuous.subtype_mk
  fun_prop

theorem fixed_by_shears {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (ρ : GroupSp I P →* V ≃ₗ[k] V) {t : P} (ht : t ≠ 0)
    (lim : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0))
    (x : V) (smooth : IsLocallyConstant (fun g => ρ g x))
    (fixed : ∀ B : Matrix I I P, ∀ h : B.IsSymm, ρ (upper B h) x = x) :
    ∀ g, ρ g x = x := by
  let _ : MulAction (GroupSp I P) V := MulAction.compHom V ρ
  let H := MulAction.stabilizer (GroupSp I P) x
  have op : IsOpen (H : Set (GroupSp I P)) := smooth.isOpen_fiber x
  have zero : bottomScalar I (0 : P) = 1 := by
    apply Subtype.ext
    change fromBlocks 1 0 ((0:P) • (1 : Matrix I I P)) 1 = 1
    rw [zero_smul,fromBlocks_one]
  have nb := (op.preimage continuous_lower).eventually_mem (show (0 : P) ∈
    (bottomScalar I) ⁻¹' (H : Set (GroupSp I P)) by
      change bottomScalar I 0 ∈ H
      rw [zero]
      exact H.one_mem)
  obtain ⟨n,hn⟩ := (lim.eventually nb).exists
  have full : H = ⊤ := one_lower fixed (pow_ne_zero n ht) hn
  exact fun g => show g ∈ H by rw [full]; trivial

end ACSP.Sp
