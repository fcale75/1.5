import ACSP.TwoSeries

/-!
# Evaluation on the last principal layer

An integral representative C where the eigenfunction is nonzero
conjugates the trace matrix to an upper triangular one. Evaluation
on diagonal elements is valid for every integral lift of a residue
class, in particular for the integers occurring in powers of 1+p.
-/
namespace ACSP.Picard.GLTwo
open Matrix
open scoped Matrix
noncomputable section

variable {F K V : Type} [Field F] [Field K] [AddCommGroup V] [Module K V]
    {O : Subring F} {p m : ℕ} [Fact p.Prime] {r : O →+* ZMod p}
    {φ : ZMod p → Kˣ} {d : Fin 2 → ZMod p} {ρ : GL (Fin 2) F →* V ≃ₗ[K] V} {x : V}

theorem conjugate {b : O} {g : GL (Fin 2) F} {X : Bin O}
    (hx : g.val = entry b X) (C : GL (Fin 2) O) :
    ((integral O C)⁻¹ * g * integral O C).val = entry b (C.inv * X * C.val) := by
  rw [← map_inv,Units.val_mul,Units.val_mul,hx]
  change O.subtype.mapMatrix C.inv * entry b X * O.subtype.mapMatrix C.val = _
  rw [entry,entry,← map_mul,← map_mul,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    C.inv_val,Matrix.mul_smul,Matrix.smul_mul]

theorem single_entry (b z : O) (i j : Fin 2) :
    entry b (single i j z) = 1 + single i j (b.val*z.val) := by
  ext a c
  simp only [entry_val,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,
    Matrix.map_apply,Matrix.single_apply,Subring.subtype_apply]
  split_ifs <;> simp

def coordinate (i : Fin 2) : Fˣ →* (Fin 2 → Fˣ) where
  toFun s := fun j => if j = i then s else 1
  map_one' := by ext; simp
  map_mul' _ _ := by funext j; simp only [Pi.mul_apply]; split <;> simp

theorem diagonal_entry {s : Fˣ} {b z : O} (e : s.val = 1 + b.val*z.val) (i : Fin 2) :
    (diagGL (coordinate i s)).val = entry b (single i i z) := by
  rw [single_entry,diagGL_val]
  ext a c
  by_cases h : a = c
  · subst c
    by_cases f : a = i <;> simp [coordinate,Matrix.single_apply,f,e]
    exact fun u => (f u.symm).elim
  · simp [h,Matrix.single_apply]
    intro ha hc
    exact (h (ha.symm.trans hc)).elim

variable [TopologicalSpace F]

theorem value (B : Series O ρ x) (act : Layer m r φ d ρ x)
    (C : GL (Fin 2) O) (i j : Fin 2) (z : O) (g : GL (Fin 2) F)
    (eq : g.val = entry ((p:O)^(2*m+1)) (single i j z)) :
    B.f x (g * integral O C) =
      (φ (r z * ((GeneralLinearGroup.map r C).val * diagonal d *
        (GeneralLinearGroup.map r C).inv) j i) : K) * B.f x (integral O C) := by
  let h := integral O C
  let X := single i j z
  have e := B.equiv x (h⁻¹ * g * h) h
  have red : r.mapMatrix X = single i j (r z) := by
    ext a b
    simp only [X,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.single_apply]
    split <;> simp
  rw [← mul_assoc h,mul_inv_cancel_left,act _ _ (conjugate eq C),map_smul,Pi.smul_apply,
    smul_eq_mul,map_mul,map_mul,red,← Matrix.mul_assoc (diagonal d),trace_mul_cycle,
    ← Matrix.mul_assoc,trace_mul_comm _ (single i j (r z)),trace_single_mul,smul_eq_mul] at e
  exact e.symm

omit [TopologicalSpace F] in
theorem upper_direction {i j : Fin 2} (lt : i < j) (b : O) :
    ∃ g ∈ upperOnes (Fin 2) F, g.val = entry b (single i j 1) := by
  let g := GeneralLinearGroup.transvection i j lt.ne b.val
  have hg : g.val = 1 + single i j b.val := rfl
  refine ⟨g,⟨?_,?_⟩,by rw [single_entry,Subring.coe_one,mul_one,hg]⟩
  · intro a c ca
    change c < a at ca
    rw [hg,Matrix.add_apply,Matrix.one_apply_ne ca.ne',Matrix.single_apply]
    split_ifs with eq
    · obtain ⟨rfl,rfl⟩ := eq
      exact (lt_asymm lt ca).elim
    exact zero_add _
  intro a
  rw [hg,Matrix.add_apply,Matrix.one_apply_eq,Matrix.single_apply]
  split_ifs with eq
  · obtain ⟨rfl,rfl⟩ := eq
    exact (lt_irrefl _ lt).elim
  exact add_zero _

theorem parameters (B : Series O ρ x) (act : Layer m r φ d ρ x)
    (add : ∀ a b, φ (a+b) = φ a * φ b) (nt : ∃ a, φ a ≠ 1)
    (reg : Function.Injective d) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ i (s : Fˣ) (u : ℕ),
      s.val = 1 + (p:F)^(2*m+1)*(u:F) → B.χ (coordinate i s) = φ (u • d (σ i)) := by
  obtain ⟨_,⟨C,rfl⟩,nz⟩ := B.witness
  let R := GeneralLinearGroup.map r C
  let M := R.val * diagonal d * R.inv
  have tri (i j) (lt : i < j) : M j i = 0 := by
    obtain ⟨g,upper,hg⟩ := upper_direction lt ((p:O)^(2*m+1))
    have e := value B act C i j 1 g hg
    rw [B.unip _ upper,map_one,one_mul] at e
    apply injective add nt
    rw [Duality.zero add]
    exact Units.ext (mul_right_cancel₀ nz (e.symm.trans (one_mul _).symm))
  have eq : M * R.val = R.val * diagonal d := by
    unfold M
    rw [Matrix.mul_assoc,R.inv_val,Matrix.mul_one]
  obtain ⟨σ,hσ⟩ := triangular_parameters d reg R M eq tri
  refine ⟨σ,fun i s u hu => ?_⟩
  have e : s.val = 1 + ((p:O)^(2*m+1)).val * (u:O).val := by
    rw [Subring.coe_pow,Subring.coe_natCast,Subring.coe_natCast,hu]
  have a := value B act C i i (u:O) _ (diagonal_entry e i)
  rw [B.torus,map_natCast,← nsmul_eq_mul] at a
  rw [← hσ i]
  exact Units.ext (mul_right_cancel₀ nz a)

end
end ACSP.Picard.GLTwo
