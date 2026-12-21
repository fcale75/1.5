import ACSP.ShearAveraging
import ACSP.Punctured

/-!
# Symplectic factors at the places above a split prime

Embed the actual symplectic groups in an ambient group. Their
ordinary factorization and commutation laws give the places in the
simultaneous projection argument. The change of basis in the Levi
is U A U⁻¹ and the change on the upper shears is U B Uᵀ.
-/
namespace ACSP.Sp
open Matrix Frequency Shear Filter Topology
open scoped Matrix
noncomputable section

variable {P k G I : Type*} [Field P] [Field k] [Group G]

structure Factors (P G I : Type*) [Field P] [Group G] where
  j : I → GroupSp (Fin 3) P →* G
  inj : ∀ i, Function.Injective (j i)
  apart : ∀ i l, i ≠ l → ∀ a b, Commute (j i a) (j l b)
  split : ∀ i (g : G), ∃ b : G, ∃ a, g = b * j i a ∧ ∀ h, Commute b (j i h)

namespace Factors

variable (J : Factors P G I)

def incl (i : I) := (J.j i).comp (N (Fin 3) P).subtype

def places (k : Type*) [Field k] : Places k G I where
  P i := (J.j i).range
  N i := (J.incl i).range
  sub _ := by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  split i g := by
    obtain ⟨b,a,e,h⟩ := J.split i g
    refine ⟨b,(J.j i).rangeRestrict a,e,?_⟩
    rintro ⟨_,n,rfl⟩
    exact h n.val
  apart := by
    rintro i l ne _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact J.apart i l ne a b.val
  high := fun _ _ => False
  level := fun _ _ => ⊥

def shearEquiv (k : Type*) [Field k] (i : I) : N (Fin 3) P ≃* (J.places k).N i :=
  MulEquiv.ofBijective (J.incl i).rangeRestrict
    ⟨fun _ _ e => Subtype.ext (J.inj i (congrArg Subtype.val e)),
      (J.incl i).rangeRestrict_surjective⟩

theorem shear_val (i : I) (n : N (Fin 3) P) :
    (J.shearEquiv k i n).val = J.j i n.val := rfl

end Factors

def asUnit (A : Mat P) : GL (Fin 3) P := by
  classical
  exact if h : IsUnit A then h.unit else 1

theorem asUnit_val {A : Mat P} (h : IsUnit A) : (asUnit A).val = A := by
  simp [asUnit,h]

theorem asUnit_eq (A : GL (Fin 3) P) : asUnit A.val = A :=
  Units.ext (asUnit_val A.isUnit)

def changeBasis (U A : Mat P) := asUnit U * asUnit A * (asUnit U)⁻¹

theorem change_one (U : Mat P) : changeBasis U 1 = 1 := by
  have h : asUnit (1 : Mat P) = 1 := Units.ext (asUnit_val isUnit_one)
  simp [changeBasis,h]

theorem upper_congr {A B : Mat P} (ha : A.IsSymm) (hb : B.IsSymm) (h : A = B) :
    upper A ha = upper B hb := by subst B; rfl

theorem matrix_change {U A B L : Mat P} (e : L * U = U * A) :
    L * (U * B * Uᵀ) * Lᵀ = U * B * Uᵀ + U * (A * B * Aᵀ - B) * Uᵀ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,e,Matrix.mul_assoc _ Uᵀ,← transpose_mul,e,transpose_mul]
  simp [Matrix.mul_assoc]

theorem change_shear {U A B : Mat P} (hu : IsUnit U) (ha : IsUnit A) (hb : B.IsSymm) :
    (upper _ (Shear.symmetric hb U))⁻¹ * levi (changeBasis U A) *
        upper _ (Shear.symmetric hb U) =
      upper _ (Shear.symmetric ((Shear.symmetric hb A).sub hb) U) * levi (changeBasis U A) := by
  let L := changeBasis U A
  let D := U * B * Uᵀ
  have e : L.val * U = U * A := by
    unfold L changeBasis
    have inv : ((asUnit U)⁻¹).val * U = 1 := by
      simpa only [asUnit_val hu] using Units.inv_mul (asUnit U)
    rw [Units.val_mul,Units.val_mul,Matrix.mul_assoc,inv,Matrix.mul_one,asUnit_val ha,asUnit_val hu]
  have eq : L.val * D * L.valᵀ = D + U * (A * B * Aᵀ - B) * Uᵀ := matrix_change e
  rw [mul_assoc,inv_mul_eq_iff_eq_mul,levi_shear,← mul_assoc (upper _ (Shear.symmetric hb U)),← upper_add]
  exact congrArg (fun z => z * levi L) (upper_congr _ _ eq)

namespace Factors
variable (J : Factors P G I) {t : P} {K : Set (Mat P)} {ψ : P → kˣ}

def coordinates (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (units : ∀ n, ∀ X ∈ K, IsUnit (g t n X)) : Coordinates (J.places k) t K ψ where
  shear i B := J.shearEquiv k i ((pairing add).shear B)
  char i M := (traceChar add M).comp (J.shearEquiv k i).symm.toMonoidHom
  pairing i M B h := by
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
    exact (pairing add).formula M B h
  levi i U A := (J.j i).rangeRestrict (Sp.levi (changeBasis U A))
  one i U _ := by apply Subtype.ext; change J.j i (Sp.levi (changeBasis U 1)) = 1; simp [change_one]
  relation i U hu n X hx B hb := by
    simp only [shear_eq _ _ (Shear.symmetric hb U),shear_eq _ _
      (Shear.symmetric ((Shear.symmetric hb (g t n X)).sub hb) U),shear_val]
    have result := congrArg (J.j i) (change_shear hu (units n X hx) hb)
    rw [map_mul,map_mul,map_inv,map_mul] at result
    exact result

end Factors
end
end ACSP.Sp
