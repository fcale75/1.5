import ACSP.DualTateTest

/-! # Enlarging a group of homomorphisms by selected halves

An odd divisor of an element of S still belongs to S whenever 2H ≤ S.
This permits passage from H to S/2 without affecting odd divisibility. -/
namespace ACSP.Arithmetic.HamiltonSplit.DualMaps
noncomputable section
variable {F I k X Y H V : Type} [Field F] [NumberField F]
    [Field k] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup H] [AddCommGroup V]
    (D : DualMaps F I k X Y H V) (S : AddSubgroup H)
    (twice : ∀ f, f + f ∈ S) (half : X →+ X) (law : ∀ x, half x + half x = x)

include twice in
theorem odd_member {p : ℕ} (o : Odd p) {f : H} (h : p • f ∈ S) : f ∈ S := by
  obtain ⟨n,rfl⟩ := o
  rw [add_smul,one_smul,mul_smul,two_smul] at h
  exact (S.add_mem_cancel_left (twice _)).mp h

def lift (twice : ∀ f, f + f ∈ S) : H →+ S :=
  AddMonoidHom.mk' (fun f => ⟨f+f,twice f⟩) (fun f g =>
    Subtype.ext (show f + g + (f + g) = f + f + (g + g) by abel))

def evaluation : S →+ (X →+ Y) :=
  AddMonoidHom.mk' (fun f => (D.ev f.val).comp half)
    (fun f g => AddMonoidHom.ext fun x => by
      change D.ev (f.val+g.val) (half x) = D.ev f.val (half x) + D.ev g.val (half x)
      rw [map_add,AddMonoidHom.add_apply])

include law in
theorem eval_double (f : S) (x : X) :
    D.evaluation S half f (x + x) = D.ev f.val x := by
  change D.ev f.val (half (x+x)) = _
  rw [map_add,law]

variable [Module ℚ V]

def halves (twice : ∀ f, f + f ∈ S) (law : ∀ x, half x + half x = x) :
    DualMaps F I k X Y S V where
  matrix := (2:ℚ)⁻¹ • (D.matrix.comp S.subtype)
  ev := D.evaluation S half
  test := D.test
  detect := D.detect
  factor := by
    intro p prime odd f zero
    obtain ⟨g,hg⟩ := D.factor p prime odd f.val (fun x hx => by
      rw [← D.eval_double S half law f x]
      exact zero _ (by rw [smul_add,hx,zero_add]))
    have mem : p • g ∈ S := hg ▸ f.property
    exact ⟨⟨g,odd_member S twice odd mem⟩,Subtype.ext hg⟩

local notation "D₂" => halves D S half twice law

theorem lift_matrix (f : H) : (D₂).matrix (lift S twice f) = D.matrix f := by
  change (2:ℚ)⁻¹ • D.matrix (f+f) = _
  rw [map_add,← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem lift_eval (f : H) (x : X) : (D₂).ev (lift S twice f) x = D.ev f x := by
  change D.ev (f+f) (half x) = _
  rw [map_add,AddMonoidHom.add_apply,← map_add,law]

theorem halves_faithful (faith : Function.Injective D.matrix) :
    Function.Injective (D₂).matrix := by
  intro f g eq
  exact Subtype.ext (faith (smul_right_injective V
    (inv_ne_zero (by norm_num : (2:ℚ) ≠ 0)) eq))

theorem halves_evaluation (faith : Function.Injective D.ev) :
    Function.Injective (D₂).ev := by
  intro f g eq
  refine Subtype.ext (faith (AddMonoidHom.ext fun x => ?_))
  rw [← D.eval_double S half law f x,← D.eval_double S half law g x]
  exact DFunLike.congr_fun eq (x+x)

end
end ACSP.Arithmetic.HamiltonSplit.DualMaps
