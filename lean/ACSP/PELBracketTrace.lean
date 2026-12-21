import ACSP.PELAdjointTrace

/-! # Positive trace for the adjoint action on an invariant subspace -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open Module
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : LinearMap.BilinForm ℝ V)
variable (nd : q.Nondegenerate)
local notation "A" => Module.End ℝ V
local notation "tr" => LinearMap.trace ℝ V
local notation "adq" => leftAdj q nd

theorem leftAdj_twice (symm : q.IsSymm) (X : A) : adq (adq X) = X := by
  symm
  apply (LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate q nd _ _).mp
  intro x y
  rw [symm.eq,symm.eq x (adq X y),leftAdj_apply]

theorem operatorForm_bracket (symm : q.IsSymm) (X Y Z : A) :
    operatorForm q nd (X*Y - Y*X) Z =
      operatorForm q nd Y (adq X * Z - Z * adq X) := by
  rw [operatorForm_apply,operatorForm_apply,map_sub,map_sub,leftAdj_mul,leftAdj_mul,
    leftAdj_mul,leftAdj_mul,leftAdj_twice _ _ symm]
  simp only [sub_mul,mul_sub,map_sub,← mul_assoc]
  rw [LinearMap.trace_mul_cycle ℝ (adq Y) Z (adq X),
    LinearMap.trace_mul_cycle ℝ (adq Z) Y X]

variable (space : Submodule ℝ (Module.End ℝ V))

def traceFormOn : LinearMap.BilinForm ℝ space :=
  LinearMap.BilinForm.comp (operatorForm q nd) space.subtype space.subtype

theorem bracket_trace_pos (symm : q.IsSymm) (pos : ∀ x, x ≠ 0 → 0 < q x x)
    (X : A) (U W : Module.End ℝ space) (nz : U ≠ 0)
    (hu : ∀ y : space, (U y).val = X * y.val - y.val * X)
    (hw : ∀ y : space, (W y).val = adq X * y.val - y.val * adq X) :
    0 < LinearMap.trace ℝ space (W * U) := by
  have s : (traceFormOn q nd space).IsSymm :=
    ⟨fun x y => (operatorForm_symm q nd).eq x.val y.val⟩
  apply trace_adjoint_positive (traceFormOn q nd space) s _ U W _ nz
  · intro x nx
    exact operatorForm_pos q nd symm pos x.val (fun e => nx (Subtype.ext e))
  intro x y
  rw [s.eq,s.eq x (U y)]
  change operatorForm q nd y.val (W x).val = operatorForm q nd (U y).val x.val
  rw [hu,hw,operatorForm_bracket _ _ symm]

end
end ACSP.Picard.Sim.PEL

