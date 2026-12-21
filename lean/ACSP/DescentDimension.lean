import ACSP.DescentArithmetic
import ACSP.DescentIsomorphism

/-! # Finite-dimensional degree one over arbitrary coefficient fields

A class is determined by its periods on generators of the stabilizer
of one label from each orbit. These give a finite family of linear
coordinates even when the coefficient field is infinite. -/
namespace ACSP.Picard.Singular.DescentClasses
noncomputable section
variable {Γ X : Type} [Group Γ] [MulAction Γ X] (k : Type) [Field k]
local notation "Q" => Quotient (MulAction.orbitRel Γ X)

def period (x : X) (g : MulAction.stabilizer Γ x) : DescentClasses Γ X k →ₗ[k] k :=
  let ev : actionCycles Γ X k →ₗ[k] k :=
    { toFun := fun c => c.val g.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (changeFrame Γ X k).range.liftQ ev (by
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    change b (g.val • x) - b x = 0
    rw [MulAction.mem_stabilizer_iff.mp g.property,sub_self])

theorem period_injective
    (S : ∀ q : Q, Set (MulAction.stabilizer Γ q.out))
    (gen : ∀ q : Q, Subgroup.closure (S q) = ⊤) :
    Function.Injective (LinearMap.pi (fun i : Σ q : Q, S q => period k i.1.out i.2.val)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c h
  obtain ⟨z,rfl⟩ := onto c
  apply (zero z).mpr
  apply exact_of_stabilizers
  intro q g
  have sub : Subgroup.closure (S q) ≤ (character q.out z).ker := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    apply MonoidHom.mem_ker.mpr
    exact congrArg Multiplicative.ofAdd
      (show z.val x.val q.out = 0 from congrFun h ⟨q,x,hx⟩)
  exact congrArg Multiplicative.toAdd
    (show character q.out z g = 1 from MonoidHom.mem_ker.mp (sub (by rw [gen]; trivial)))

theorem finiteDimensional (orbits : Finite (Quotient (MulAction.orbitRel Γ X)))
    (fg : ∀ q : Q, Group.FG (MulAction.stabilizer Γ q.out)) :
    FiniteDimensional k (DescentClasses Γ X k) := by
  choose S gen fin using fun q => Group.fg_iff.mp (fg q)
  have : ∀ q, Finite (S q) := fun q => (fin q).to_subtype
  exact FiniteDimensional.of_injective _ (period_injective k S gen)

end
end ACSP.Picard.Singular.DescentClasses
