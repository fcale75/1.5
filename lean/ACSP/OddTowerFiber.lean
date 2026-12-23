import ACSP.OddTowerRestriction

/-!
# Values of a vector on the punctured coordinate space

The value at u belongs to the twisted quotient at c e₁ e₁ᵀ. Transport
uses any A with Aᵀ e₁ = u. Detection by these values is independent of
the choice. To obtain the action formulas we also need the stabilizer
of the first column to act trivially on this quotient.
-/
namespace ACSP.Sp.PlaneTest
open Matrix Frequency
open scoped Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp I P →* V ≃ₗ[k] V) (c : P) (i₀ : I)

def point (c : P) (u : I → P) : Matrix I I P := of (fun a b => c * u a * u b)

theorem point_change (A : GL I P) (u : I → P) :
    A.valᵀ * point c u * A.val = point c (A.valᵀ *ᵥ u) := by
  have eq (z : I → P) : point c z = c • vecMulVec z z := by
    ext i j
    simp [point,vecMulVec_apply,mul_assoc]
  rw [eq,eq,Matrix.mul_smul,Matrix.smul_mul,mul_vecMulVec,vecMulVec_mul,mulVec_transpose]

def first (i₀ : I) (P : Type*) [Field P] : I → P := Pi.single i₀ 1

omit [Fintype I] in
theorem first_ne : first i₀ P ≠ 0 :=
  fun h => (one_ne_zero (α := P)) (by simpa [first] using congrFun h i₀)

omit [Fintype I] in
theorem point_first : point c (first i₀ P) = single i₀ i₀ c := by
  ext i j
  simp only [point,of_apply,first,Pi.single_apply,single_apply]
  split_ifs <;> grind

def atFirst := relations (ρ.comp (N I P).subtype)
  (traceChar add (point c (first i₀ P)))

abbrev Fiber := V ⧸ atFirst add ρ c i₀

def value (A : GL I P) : V →ₗ[k] Fiber add ρ c i₀ :=
  (atFirst add ρ c i₀).mkQ.comp (ρ (levi A)).toLinearMap

theorem move_back (A : GL I P) (u : I → P) :
    (A⁻¹).valᵀ *ᵥ (A.valᵀ *ᵥ u) = u := by
  rw [mulVec_mulVec,← transpose_mul,Units.mul_inv,transpose_one,one_mulVec]

theorem detects_point (A : GL I P) (x : V) :
    value add ρ c i₀ A x ≠ 0 ↔ frequency add ρ (point c (A.valᵀ *ᵥ first i₀ P)) x := by
  change frequency add ρ (point c (first i₀ P)) (ρ (levi A) x) ↔ _
  constructor
  · intro h
    have e := transport add ρ h A
    rw [point_change,← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one] at e
    exact e
  · intro h
    have e := transport add ρ h A⁻¹
    rw [point_change,move_back,map_inv levi,inv_inv] at e
    exact e

def StabTrivial : Prop :=
  ∀ A : GL I P, A.valᵀ *ᵥ first i₀ P = first i₀ P →
    ∀ x : V, value add ρ c i₀ A x = (atFirst add ρ c i₀).mkQ x

theorem mul_value (A B : GL I P) (x : V) :
    value add ρ c i₀ (A*B) x = value add ρ c i₀ A (ρ (levi B) x) := by
  simp only [value,LinearMap.comp_apply,LinearEquiv.coe_coe,map_mul,LinearEquiv.mul_apply]

theorem independent (stab : StabTrivial add ρ c i₀) (A B : GL I P)
    (eq : A.valᵀ *ᵥ first i₀ P = B.valᵀ *ᵥ first i₀ P) (x : V) :
    value add ρ c i₀ A x = value add ρ c i₀ B x := by
  have fix : (A*B⁻¹).valᵀ *ᵥ first i₀ P = first i₀ P := by
    rw [Units.val_mul,transpose_mul,← mulVec_mulVec,eq,move_back]
  have e := stab (A*B⁻¹) fix (ρ (levi B) x)
  rw [← mul_value,mul_assoc,inv_mul_cancel,mul_one] at e
  exact e

def choice (u : I → P) (nu : u ≠ 0) : GL I P :=
  Classical.choose (transitive (first_ne i₀) nu)

theorem choice_eq (u : I → P) (nu : u ≠ 0) :
    (choice i₀ u nu).valᵀ *ᵥ first i₀ P = u :=
  Classical.choose_spec (transitive (first_ne i₀) nu)

def atPoint (u : I → P) (nu : u ≠ 0) := value add ρ c i₀ (choice i₀ u nu)

theorem atPoint_ne (u : I → P) (nu : u ≠ 0) (x : V) :
    atPoint add ρ c i₀ u nu x ≠ 0 ↔ frequency add ρ (point c u) x := by
  rw [atPoint,detects_point,choice_eq]

theorem moved_ne (A : GL I P) {u : I → P} (nu : u ≠ 0) :
    A.valᵀ *ᵥ u ≠ 0 := by
  intro e
  have h := move_back A u
  rw [e,mulVec_zero] at h
  exact nu h.symm

theorem eval_levi (stab : StabTrivial add ρ c i₀) (u : I → P) (nu : u ≠ 0)
    (A : GL I P) (x : V) :
    atPoint add ρ c i₀ u nu (ρ (levi A) x) =
      atPoint add ρ c i₀ (A.valᵀ *ᵥ u) (moved_ne A nu) x := by
  unfold atPoint
  rw [← mul_value]
  apply independent add ρ c i₀ stab
  rw [Units.val_mul,transpose_mul,← mulVec_mulVec,choice_eq,choice_eq]

theorem eval_shear (u : I → P) (nu : u ≠ 0)
    (B : Matrix I I P) (sym : B.IsSymm) (x : V) :
    atPoint add ρ c i₀ u nu (ρ (upper B sym) x) =
      (ψ (trace (point c u * B)) : k) • atPoint add ρ c i₀ u nu x := by
  let A := choice i₀ u nu
  let W := atFirst add ρ c i₀
  let y := ρ (levi A) x
  let C := A.val * B * A.valᵀ
  have rel : ρ (upper C (conjugate_param A B sym)) y -
      (ψ (trace (point c (first i₀ P) * C)) : k) • y ∈ W :=
    Submodule.subset_span ⟨(n C (conjugate_param A B sym),y),rfl⟩
  have z : W.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr rel
  have move : A.valᵀ *ᵥ first i₀ P = u := choice_eq i₀ u nu
  unfold C at z
  rw [map_sub,map_smul,sub_eq_zero,trace_change_full,point_change,move] at z
  change W.mkQ (ρ (levi A) (ρ (upper B sym) x)) = (ψ _ : k) • W.mkQ y
  rw [← LinearEquiv.mul_apply,← map_mul,levi_shear,map_mul,LinearEquiv.mul_apply]
  exact z

end
end ACSP.Sp.PlaneTest

