import ACSP.FourierJacquet

/-! # Removing exceptional characters

Translation by a has no eigenvectors of finite support if each forward
orbit is infinite. Subtracting the scalar c therefore removes the test
characters with χ(a) = c without losing information. -/
namespace ACSP.Picard.OrbitCharacters
noncomputable section
variable {T X K : Type} [CommGroup T] [MulAction T X] [Field K]

def shiftSum (a : T) : (X →₀ K) ≃ₗ[K] (X →₀ K) :=
  Finsupp.domLCongr (MulAction.toPerm a)

theorem shift_apply (a : T) (b : X →₀ K) (x : X) :
    shiftSum a b (a • x) = b x := by
  change Finsupp.equivMapDomain (MulAction.toPerm a) b ((MulAction.toPerm a) x) = b x
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]

theorem shift_zero (a : T) (inf : ∀ x : X, Function.Injective (fun n : ℕ => a ^ n • x))
    (c : K) (b : X →₀ K) (h : shiftSum a b - c • b = 0) : b = 0 := by
  ext x
  by_contra nz
  have mem (n : ℕ) : b (a ^ n • x) ≠ 0 := by
    induction n with
    | zero => simpa using nz
    | succ n ih =>
      rw [pow_succ',mul_smul]
      intro z
      apply ih
      rw [← shift_apply a b (a^n • x),sub_eq_zero.mp h,Finsupp.smul_apply,z,smul_zero]
  apply Set.infinite_range_of_injective (inf x)
  apply b.support.finite_toSet.subset
  rintro _ ⟨n,rfl⟩
  exact Finsupp.mem_support_iff.mpr (mem n)

theorem shift_test (a : T) (χ : T →* Kˣ) (f : X → K)
    (act : ∀ t x, f (t • x) = (χ t).val * f x) (b : X →₀ K) :
    Finsupp.linearCombination K f (shiftSum a b) =
      (χ a).val * Finsupp.linearCombination K f b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,mul_add]
  | single x c =>
    rw [shiftSum,Finsupp.domLCongr_single,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,smul_eq_mul,smul_eq_mul]
    change c * f (a • x) = _
    rw [act]
    ring

variable [IsAlgClosed K] [CharZero K]

theorem detect_avoiding (s : Finset (T × K))
    (inf : ∀ p ∈ s, ∀ x : X, Function.Injective (fun n : ℕ => p.1 ^ n • x)) (b : X →₀ K)
    (h : ∀ χ : T →* Kˣ, (∀ p ∈ s, (χ p.1).val ≠ p.2) →
      ∀ f : X → K, (∀ a z, f (a • z) = (χ a).val * f z) →
        Finsupp.linearCombination K f b = 0) : b = 0 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    apply detect T
    intro χ f act
    exact h χ (by simp) f act
  | @insert p s _ ih =>
    apply shift_zero p.1 (inf p (Finset.mem_insert_self _ _)) p.2 b
    apply ih (fun q hq => inf q (Finset.mem_insert_of_mem hq))
    intro χ avoid f act
    rw [map_sub,map_smul,shift_test p.1 χ f act,smul_eq_mul,← sub_mul]
    by_cases e : (χ p.1).val = p.2
    · rw [e,sub_self,zero_mul]
    rw [h χ (by simpa only [Finset.forall_mem_insert] using And.intro e avoid) f act,mul_zero]

end
end ACSP.Picard.OrbitCharacters
