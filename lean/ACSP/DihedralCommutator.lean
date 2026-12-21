import ACSP.DihedralProduct

/-! # The translation quotient of the closed commutator subgroup -/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {C : Type} [Group C] [TopologicalSpace C] {r : ℕ} [Fact r.Prime]
    {κ : C →* ℤˣ}

open scoped commutatorElement

theorem translation_commutator (a : ℕ → ZMod r) :
    let t : Target r := ⟨Multiplicative.ofAdd a,1⟩
    let s : Target r := ⟨1,-1⟩
    ⁅t,s⁆ = ⟨Multiplicative.ofAdd (a + a),1⟩ := by
  intro t s
  rw [commutatorElement_def]
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    change ((a + (1 : ℤˣ) • (0 : ℕ → ZMod r)) +
      ((1 : ℤˣ) * -1) • ((1 : ℤˣ)⁻¹ • (-a))) +
      ((1 : ℤˣ) * -1 * 1⁻¹) • ((-1 : ℤˣ)⁻¹ • (-(0 : ℕ → ZMod r))) = a + a
    simp [Units.smul_def]
  simp [t,s]

variable [IsTopologicalGroup C] [Fact (2 < r)]

theorem closed_commutator_quotient (q : C →* Target r)
    (ct : Continuous q) (sur : Function.Surjective q) :
    ∃ f : (commutator C).topologicalClosure →* Multiplicative (ℕ → ZMod r),
      Continuous f ∧ Function.Surjective f := by
  let σ : C →* ℤˣ := SemidirectProduct.rightHom.comp q
  have cont : Continuous (fun x => coordinates r (q x)) := continuous_induced_rng.mp ct
  have cl : IsClosed (σ.ker : Set C) := isClosed_singleton.preimage cont.snd
  have le : (commutator C).topologicalClosure ≤ σ.ker :=
    Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker σ) cl
  let f := MonoidHom.mk' (fun x : (commutator C).topologicalClosure => (q x.val).left)
    (fun x y => by
      have h : (q x.val).right = 1 := MonoidHom.mem_ker.mp (le x.property)
      rw [Subgroup.coe_mul,map_mul,SemidirectProduct.mul_left,h,map_one]
      rfl)
  refine ⟨f,cont.fst.comp continuous_subtype_val,?_⟩
  intro y
  have two : (2 : ZMod r) ≠ 0 := by
    have lt := Fact.out (p := 2 < r)
    intro z
    exact lt.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (ZMod r) r 2).mp
      (by simpa using z)))
  let a := fun i => y.toAdd i / 2
  have dbl : a + a = y.toAdd := by
    funext i
    exact (two_mul (a i)).symm.trans (mul_div_cancel₀ _ two)
  obtain ⟨t,ht⟩ := sur ⟨Multiplicative.ofAdd a,1⟩
  obtain ⟨s,hs⟩ := sur ⟨1,-1⟩
  have m : ⁅t,s⁆ ∈ commutator C :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  refine ⟨⟨⁅t,s⁆,Subgroup.le_topologicalClosure _ m⟩,?_⟩
  change (q ⁅t,s⁆).left = y
  rw [map_commutatorElement,ht,hs,translation_commutator,dbl]
  rfl

end
end ACSP.Arithmetic.Dihedral
