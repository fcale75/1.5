import ACSP.DescentClasses
import ACSP.DetectOnIntegral

/-! # Finiteness by restriction to the component stabilizers -/
namespace ACSP.Picard.Singular.DescentClasses
noncomputable section
variable {Γ X k : Type} [Group Γ] [MulAction Γ X] [Field k]

/-- If all the stabilizer characters vanish, integrate from one chosen
base point of each orbit. -/
theorem exact_of_stabilizers (c : actionCycles Γ X k)
    (h : ∀ q : Quotient (MulAction.orbitRel Γ X),
      ∀ g : MulAction.stabilizer Γ q.out, c.val g.val q.out = 0) : exactAction c := by
  let p := Quotient.mk (MulAction.orbitRel Γ X)
  have lift (x : X) : ∃ g : Γ, g • (p x).out = x :=
    MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (p x)).symm)
  choose t ht using lift
  refine ⟨fun x => c.val (t x) (p x).out,fun g x => ?_⟩
  have same : p (g • x) = p x :=
    Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)
  have target := ht (g • x)
  rw [same] at target
  let b := t (g • x)
  have st : b⁻¹ * (g * t x) ∈ MulAction.stabilizer Γ (p x).out := by
    rw [MulAction.mem_stabilizer_iff,mul_smul,mul_smul,ht,inv_smul_eq_iff]
    exact target.symm
  have e := c.property b (b⁻¹ * (g * t x)) (p x).out
  rw [mul_inv_cancel_left,c.property g,ht,MulAction.mem_stabilizer_iff.mp st,
    show c.val (b⁻¹ * (g * t x)) (p x).out = 0 from h (p x) ⟨_,st⟩,add_zero] at e
  dsimp only
  rw [same,eq_sub_iff_add_eq]
  exact e

def character (x : X) (c : actionCycles Γ X k) : MulAction.stabilizer Γ x →* Multiplicative k where
  toFun g := Multiplicative.ofAdd (c.val g.val x)
  map_one' := by
    have h := c.property 1 1 x
    rw [one_mul,one_smul] at h
    exact congrArg Multiplicative.ofAdd (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_mul' g h := by
    change Multiplicative.ofAdd (c.val (g.val * h.val) x) = _
    rw [c.property,MulAction.mem_stabilizer_iff.mp h.property]
    rfl

theorem finite [Finite k] (orbits : Finite (Quotient (MulAction.orbitRel Γ X)))
    (fg : ∀ q : Quotient (MulAction.orbitRel Γ X), Group.FG (MulAction.stabilizer Γ q.out)) :
    Finite (DescentClasses Γ X k) := by
  let Q := Quotient (MulAction.orbitRel Γ X)
  let T (q : Q) := MulAction.stabilizer Γ q.out →* Multiplicative k
  have ft (q : Q) : Finite (T q) := by
    have := fg q
    exact Arithmetic.finite_homs_of_fg
  choose r hr using (onto (Γ := Γ) (X := X) (k := k))
  apply Finite.of_injective (fun x : DescentClasses Γ X k => fun q : Q => character q.out (r x))
  intro x y he
  have ex : exactAction (r x - r y) := by
    apply exact_of_stabilizers
    intro q g
    exact sub_eq_zero.mpr (congrArg Multiplicative.toAdd
      (DFunLike.congr_fun (congrFun he q) g))
  have z := (zero _).mpr ex
  rwa [map_sub,hr,hr,sub_eq_zero] at z

end
end ACSP.Picard.Singular.DescentClasses
