import ACSP.FrameEvaluation

/-! # Constructing the fourth power linear system from one section -/
namespace ACSP.Arithmetic.HamiltonSplit
noncomputable section
namespace LocalFunctions.Root
open LocalFunctions
variable {k X B P : Type} [Field k] [AddCommGroup X] [AddCommGroup B] [AddCommGroup P]
    {φ : X →+ B} (D : Root k P φ)

abbrev L := D.N * D.N
abbrev M := D.L * D.L
abbrev W := D.functions.sections D.L
abbrev Y := D.functions.sections D.M

theorem opposite (a : X) :
    D.functions.Same (move D.N a * move D.N (-a)) D.L := by
  simpa only [move_zero] using
    (D.pairs a (-a) 0 0).mpr (by rw [map_neg,add_neg_cancel,map_zero,zero_add])

theorem square (a : X) : ∃ t : D.W, ∀ x,
    t.val x ≠ 0 ↔ D.s.val (x+a) ≠ 0 ∧ D.s.val (x-a) ≠ 0 := by
  obtain ⟨t,h⟩ := D.functions.transport (D.opposite a)
    (D.functions.tensor (D.functions.shift D.s a) (D.functions.shift D.s (-a)))
  refine ⟨t,fun x => ?_⟩
  rw [ne_eq,h x]
  change D.s.val (x+a) * D.s.val (x + -a) ≠ 0 ↔ _
  rw [mul_ne_zero_iff,sub_eq_add_neg]

theorem product (a : X) (s t : D.W) : ∃ u : D.Y, ∀ x,
    u.val x = 0 ↔ s.val (x+a) = 0 ∨ t.val (x-a) = 0 := by
  have iso : D.functions.Same (move D.L a * move D.L (-a)) D.M := by
    rw [show move D.L a * move D.L (-a) =
        (move D.N a * move D.N (-a)) * (move D.N a * move D.N (-a)) by
      unfold L
      rw [move_mul,move_mul,mul_mul_mul_comm]]
    exact D.functions.same_mul (D.opposite a) (D.opposite a)
  obtain ⟨u,h⟩ := D.functions.transport iso
    (D.functions.tensor (D.functions.shift s a) (D.functions.shift t (-a)))
  refine ⟨u,fun x => ?_⟩
  rw [h x]
  change s.val (x+a) * t.val (x + -a) = 0 ↔ _
  rw [mul_eq_zero,sub_eq_add_neg]

theorem free (x : X) : ∃ s : D.W, s.val x ≠ 0 := by
  let _ := D.functions.top
  let _ := D.functions.irr
  obtain ⟨z,hz⟩ := D.nz
  have op := D.functions.open_nonzero D.s
  obtain ⟨a,h₁,h₂⟩ := nonempty_preirreducible_inter
    (op.preimage (D.functions.plus x)) (op.preimage (D.functions.minus x))
    ⟨z-x,show D.s.val (x+(z-x)) ≠ 0 by rwa [show x+(z-x)=z by abel]⟩
    ⟨x-z,show D.s.val (x-(x-z)) ≠ 0 by rwa [sub_sub_cancel]⟩
  obtain ⟨s,hs⟩ := D.square a
  exact ⟨s,(hs x).mpr ⟨h₁,h₂⟩⟩

def kernels (a : X) : X → Submodule k D.W :=
  fun x => (D.functions.value D.L (x+a)).ker

theorem same_class {a b : X} (h : D.kernels a = D.kernels b) :
    (2 : ℕ) • D.delta a = (2 : ℕ) • D.delta b := by
  rw [two_smul,two_smul,← D.pairs]
  exact D.functions.same_of_kernels D.free a b h

open Classical in
/-- Normalize the class by subtracting the class of L. Only translates
of its own projective evaluation map occur. -/
def pull (v : X → Submodule k D.W) : P :=
  if h : ∃ a, D.kernels a = v then (2 : ℕ) • D.delta h.choose else 0

theorem pull_eq (a : X) : D.pull (D.kernels a) = (2 : ℕ) • D.delta a := by
  have h : ∃ b, D.kernels b = D.kernels a := ⟨a,rfl⟩
  rw [pull,dite_eq_left h]
  exact D.same_class h.choose_spec

def fourthPower : FourthPower k D.W D.Y P φ where
  top := D.functions.top
  irr := D.functions.irr
  plus := D.functions.plus
  minus := D.functions.minus
  locus := {x | D.s.val x ≠ 0}
  opens := D.functions.open_nonzero D.s
  inhabited := D.nz
  evalL := D.functions.value D.L
  evalM := D.functions.value D.M
  square := D.square
  product := D.product
  pull := D.pull
  embed := D.embed
  inj := D.inj
  polar d := by
    have eq : (fun x => (D.functions.value D.L x).ker) = D.kernels 0 := by
      funext x
      simp [kernels]
    rw [eq, D.pull_eq, D.polar]
    change (4 : ℕ) • D.delta d = (2 : ℕ) • (D.pull (D.kernels d) - (2 : ℕ) • D.delta 0)
    rw [D.pull_eq,map_zero,smul_zero,sub_zero,← mul_smul]
    rfl

end LocalFunctions.Root
end
end ACSP.Arithmetic.HamiltonSplit
