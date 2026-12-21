import ACSP.Levi

/-!
# Values of a vector on the punctured coordinate space

The value at u belongs to the twisted quotient at c e₁ e₁ᵀ. Transport
uses any A with Aᵀ e₁ = u. Detection by these values is independent of
the choice. To obtain the action formulas we also need the stabilizer
of the first column to act trivially on this quotient.
-/
namespace ACSP.Sp
open Matrix Shear Frequency
open scoped Matrix
noncomputable section

variable {P k V : Type*} [Field P] [Field k] [AddCommGroup V] [Module k V]
    {ψ : P → kˣ} (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (ρ : GroupSp (Fin 3) P →* V ≃ₗ[k] V) (c : P)

def first (P : Type*) [Field P] : Fin 3 → P := Pi.single 0 1

theorem first_ne : first P ≠ 0 :=
  fun h => (one_ne_zero (α := P)) (by simpa [first] using congrFun h 0)

theorem point_first : point c (first P) = single 0 0 c := by
  ext i j
  simp only [point,of_apply,first,Pi.single_apply,single_apply]
  split_ifs <;> grind

def atFirst := relations (ρ.comp (N (Fin 3) P).subtype)
  (traceChar add (point c (first P)))

abbrev Fiber := V ⧸ atFirst add ρ c

def value (A : GL (Fin 3) P) : V →ₗ[k] Fiber add ρ c :=
  (atFirst add ρ c).mkQ.comp (ρ (levi A)).toLinearMap

theorem move_back (A : GL (Fin 3) P) (u : Fin 3 → P) :
    (A⁻¹).valᵀ *ᵥ (A.valᵀ *ᵥ u) = u := by
  rw [mulVec_mulVec,← transpose_mul,Units.mul_inv,transpose_one,one_mulVec]

theorem detects (A : GL (Fin 3) P) (x : V) :
    value add ρ c A x ≠ 0 ↔ freq add ρ (point c (A.valᵀ *ᵥ first P)) x := by
  change freq add ρ (point c (first P)) (ρ (levi A) x) ↔ _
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
  ∀ A : GL (Fin 3) P, A.valᵀ *ᵥ first P = first P →
    ∀ x : V, value add ρ c A x = (atFirst add ρ c).mkQ x

theorem mul_value (A B : GL (Fin 3) P) (x : V) :
    value add ρ c (A*B) x = value add ρ c A (ρ (levi B) x) := by
  simp only [value,LinearMap.comp_apply,LinearEquiv.coe_coe,map_mul,LinearEquiv.mul_apply]

theorem independent (stab : StabTrivial add ρ c) (A B : GL (Fin 3) P)
    (eq : A.valᵀ *ᵥ first P = B.valᵀ *ᵥ first P) (x : V) :
    value add ρ c A x = value add ρ c B x := by
  have fix : (A*B⁻¹).valᵀ *ᵥ first P = first P := by
    rw [Units.val_mul,transpose_mul,← mulVec_mulVec,eq,move_back]
  have e := stab (A*B⁻¹) fix (ρ (levi B) x)
  rw [← mul_value,mul_assoc,inv_mul_cancel,mul_one] at e
  exact e

def choice (u : Fin 3 → P) (nu : u ≠ 0) : GL (Fin 3) P :=
  Classical.choose (transitive first_ne nu)

theorem choice_eq (u : Fin 3 → P) (nu : u ≠ 0) :
    (choice u nu).valᵀ *ᵥ first P = u :=
  Classical.choose_spec (transitive first_ne nu)

def atPoint (u : Fin 3 → P) (nu : u ≠ 0) := value add ρ c (choice u nu)

theorem atPoint_ne (u : Fin 3 → P) (nu : u ≠ 0) (x : V) :
    atPoint add ρ c u nu x ≠ 0 ↔ freq add ρ (point c u) x := by
  rw [atPoint,detects,choice_eq]

theorem moved_ne (A : GL (Fin 3) P) {u : Fin 3 → P} (nu : u ≠ 0) :
    A.valᵀ *ᵥ u ≠ 0 := by
  intro e
  have h := move_back A u
  rw [e,mulVec_zero] at h
  exact nu h.symm

theorem eval_levi (stab : StabTrivial add ρ c) (u : Fin 3 → P) (nu : u ≠ 0)
    (A : GL (Fin 3) P) (x : V) :
    atPoint add ρ c u nu (ρ (levi A) x) =
      atPoint add ρ c (A.valᵀ *ᵥ u) (moved_ne A nu) x := by
  unfold atPoint
  rw [← mul_value]
  apply independent add ρ c stab
  rw [Units.val_mul,transpose_mul,← mulVec_mulVec,choice_eq,choice_eq]

theorem eval_shear (u : Fin 3 → P) (nu : u ≠ 0)
    (B : Mat P) (sym : B.IsSymm) (x : V) :
    atPoint add ρ c u nu (ρ (upper B sym) x) =
      (ψ (trace (point c u * B)) : k) • atPoint add ρ c u nu x := by
  let A := choice u nu
  let W := atFirst add ρ c
  let y := ρ (levi A) x
  let C := A.val * B * A.valᵀ
  have rel : ρ (upper C (conjugate_param A B sym)) y -
      (ψ (trace (point c (first P) * C)) : k) • y ∈ W :=
    Submodule.subset_span ⟨(n C (conjugate_param A B sym),y),rfl⟩
  have z : W.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr rel
  have move : A.valᵀ *ᵥ first P = u := choice_eq u nu
  unfold C at z
  rw [map_sub,map_smul,sub_eq_zero,trace_change,point_change,move] at z
  change W.mkQ (ρ (levi A) (ρ (upper B sym) x)) = (ψ _ : k) • W.mkQ y
  rw [← LinearEquiv.mul_apply,← map_mul,levi_shear,map_mul,LinearEquiv.mul_apply]
  exact z

end
end ACSP.Sp
