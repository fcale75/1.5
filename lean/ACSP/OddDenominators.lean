import ACSP.ThetaLattice

/-!
# Odd denominators in the Tate module

At index j we use the domain j⁻¹Λ. The representative of the
torsion point is the further quotient by j. Its two denominators
cancel the factor j² in the commutator pairing.
-/
namespace ACSP.Inversion
open Sp Matrix
noncomputable section

@[ext] structure OddIndex where
  n : ℕ
  odd : Odd n

namespace OddIndex
variable (a j : OddIndex)

instance : One OddIndex := ⟨⟨1,odd_one⟩⟩
instance : Mul OddIndex := ⟨fun a j => ⟨a.n*j.n,a.odd.mul j.odd⟩⟩
@[simp] theorem n_one : (1 : OddIndex).n = 1 := rfl
@[simp] theorem n_mul : (a*j).n = a.n*j.n := rfl

instance : CommMonoid OddIndex where
  one_mul j := by ext; simp
  mul_one j := by ext; simp
  mul_assoc i j a := by ext; simp [mul_assoc]
  mul_comm i j := by ext; simp [mul_comm]

instance : Preorder OddIndex where
  le j r := ∃ a : OddIndex, r = a*j
  le_refl j := ⟨1,(one_mul j).symm⟩
  le_trans := by
    rintro j r s ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨b*a,(mul_assoc _ _ _).symm⟩

instance : IsDirectedOrder OddIndex :=
  ⟨fun a j => ⟨a*j,⟨j,mul_comm _ _⟩,⟨a,rfl⟩⟩⟩

theorem divides : j ≤ a*j := ⟨a,rfl⟩

theorem nz : j.n ≠ 0 := by
  obtain ⟨t,h⟩ := j.odd
  omega

variable {I P : Type} [Field P]

def domain (O : Subring P) : AddSubgroup (Vec I P) where
  carrier := {x | j.n • x ∈ Sp.Parameter.lattice O}
  zero_mem' := by simp [Sp.Parameter.lattice]
  add_mem' {x y} hx hy := by
    change j.n • (x+y) ∈ Sp.Parameter.lattice O
    rw [smul_add]
    exact fun i => O.add_mem (hx i) (hy i)
  neg_mem' {x} hx := by
    change j.n • (-x) ∈ Sp.Parameter.lattice O
    rw [smul_neg]
    exact fun i => O.neg_mem (hx i)

theorem mem_one (O : Subring P) (x : Vec I P) :
    x ∈ (1 : OddIndex).domain O ↔ x ∈ Sp.Parameter.lattice O := by
  change (1 : ℕ) • x ∈ Sp.Parameter.lattice O ↔ _
  rw [one_smul]

theorem grow {j r : OddIndex} (h : j ≤ r) (O : Subring P) :
    j.domain O (I := I) ≤ r.domain O := by
  obtain ⟨a,rfl⟩ := h
  intro x hx
  change (a.n*j.n) • x ∈ Sp.Parameter.lattice O
  rw [mul_smul]
  exact fun i => O.nsmul_mem (hx i) a.n

def rep : Vec I P →+ Vec I P where
  toFun x := (j.n : P)⁻¹ • x
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

variable [CharZero P]

theorem cast_ne : (j.n : P) ≠ 0 := Nat.cast_ne_zero.mpr j.nz

theorem recover (x : Vec I P) : j.n • j.rep x = x := by
  rw [← Nat.cast_smul_eq_nsmul P]
  exact smul_inv_smul₀ j.cast_ne x

theorem transport (x : Vec I P) : a.n • (a*j).rep x = j.rep x := by
  change a.n • (((a.n*j.n : ℕ) : P)⁻¹ • x) = (j.n : P)⁻¹ • x
  rw [Nat.cast_mul,mul_inv, mul_smul,← Nat.cast_smul_eq_nsmul P,smul_inv_smul₀ a.cast_ne]

theorem square {O : Subring P} {x : Vec I P} (hx : x ∈ j.domain O) :
    j.n^2 • j.rep x ∈ Sp.Parameter.lattice O := by
  rw [sq,mul_smul,recover]
  exact hx

variable [Fintype I] [DecidableEq I]

theorem pairing (x y : Vec I P) :
    (j.n : P)^2 * Sp.form (j.rep y) (j.rep x) = Sp.form y x := by
  have h (x : Vec I P) : (j.n : P) • j.rep x = x := by
    rw [Nat.cast_smul_eq_nsmul, recover]
  unfold Sp.form
  rw [sq,mul_assoc,← smul_eq_mul,← smul_eq_mul,
      ← smul_dotProduct, ← dotProduct_smul, ← mulVec_smul, h, h]

theorem move (g : GroupSp I P) (x : Vec I P) :
    a.n • Sp.act g⁻¹ ((a*j).rep (Sp.act g x)) = j.rep x := by
  have t : Sp.act g⁻¹ ((a*j).rep (Sp.act g x)) = (a*j).rep x := by
    change (g⁻¹).val *ᵥ (((a*j).n : P)⁻¹ • Sp.act g x) = ((a*j).n : P)⁻¹ • x
    rw [mulVec_smul,show (g⁻¹).val *ᵥ Sp.act g x = x by
      rw [← Sp.act, ← Sp.act_mul,inv_mul_cancel,Sp.act_one]]
  rw [t,transport]

end OddIndex
end
end ACSP.Inversion
