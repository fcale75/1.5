import ACSP.RootCharacter

/-!
# The quadratic character attached to a specified radicand

Construct the sign of the Galois action on any square root,
including its local constancy for the Krull topology. A negative
real image of the radicand guarantees surjectivity.
-/
namespace ACSP.TwoLines
open Filter Topology
noncomputable section

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {a : Fˣ} {ε : Quadratic Gal(Ω/F)}

theorem sign_of_square [IsGalois F Ω] [IsAlgClosed Ω] (a : Fˣ) :
    ∃ ε : Quadratic Gal(Ω/F), RootCharacter ε a ∧ IsLocallyConstant ε := by
  classical
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω a.val)
    (by decide : 0 < 2)
  let s := Multiplicative.ofAdd (1:ZMod 2)
  have ne : s ≠ 1 := one_ne_zero (α := ZMod 2)
  have neg (g : Gal(Ω/F)) (ng : g x ≠ x) : g x = -x :=
    (eq_or_eq_neg_of_sq_eq_sq _ _ (show (g x)^2 = x^2 by
      rw [← map_pow,hx,g.commutes])).resolve_left ng
  let ε : Quadratic Gal(Ω/F) := {
    toFun := fun g => if g x = x then 1 else s
    map_one' := ite_eq_left rfl
    map_mul' := by
      intro g h
      rw [AlgEquiv.mul_apply]
      by_cases e : h x = x
      · simp [e]
      rw [ite_eq_right e,neg h e,map_neg]
      by_cases f : g x = x
      · have n : -x ≠ x := fun eq => e ((neg h e).trans eq)
        rw [ite_eq_left f,f,ite_eq_right n,one_mul]
      rw [ite_eq_right f,neg g f,neg_neg,ite_eq_left rfl,quadratic_mul ne ne] }
  have iff (g) : ε g = 1 ↔ g x = x := by
    change (if g x = x then 1 else s) = 1 ↔ _
    simp [ne]
  refine ⟨ε,⟨x,hx,iff⟩,?_⟩
  have op : IsOpen (ε.ker : Set Gal(Ω/F)) := by
    have eq : ε.ker = MulAction.stabilizer Gal(Ω/F) x := by
      ext g
      exact iff g
    rw [eq]
    exact stabilizer_isOpen_of_isIntegral x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have near : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ (ε.ker : Set Gal(Ω/F)) :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (op.eventually_mem (by simp))
  filter_upwards [near] with h hh
  have eq := MonoidHom.mem_ker.mp hh
  rw [map_mul,map_inv,inv_mul_eq_one] at eq
  exact eq.symm

theorem RootCharacter.onto [IsGalois F Ω] (h : RootCharacter ε a)
    (ι : F →+* ℝ) (neg : ι a.val < 0) : Function.Surjective ε := by
  obtain ⟨x,hx,act⟩ := h
  have moved : ¬∀ g : Gal(Ω/F), g x = x := by
    intro fixed
    obtain ⟨b,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fixed
    rw [← map_pow] at hx
    have eq := (algebraMap F Ω).injective hx
    rw [← eq,map_pow] at neg
    exact (sq_nonneg _).not_gt neg
  push Not at moved
  obtain ⟨g,hg⟩ := moved
  intro b
  by_cases e : b = 1
  · exact ⟨1,(map_one ε).trans e.symm⟩
  exact ⟨g,quadratic_eq (mt (act g).mp hg) e⟩

end
end ACSP.TwoLines
