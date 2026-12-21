import ACSP.WeilInversion

/-!
# Traces for reflection on the test functions

Multiplying by an even locally constant function preserves the
image of 1 plus reflection. At any nonzero point a linear character
distinguishes it from its negative. Compactness gives every even
function vanishing at zero as a trace, independently of the Weil action.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
open scoped Matrix
noncomputable section

variable {k I P : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {ω : GroupSp I P →* Test k I P ≃ₗ[k] Test k I P} {φ : Test k I P}

def traceMap : Test k I P →ₗ[k] Test k I P := reflect + LinearMap.id

omit [Fintype I] [DecidableEq I] in
theorem trace_val (f : Test k I P) (x : I → P) :
    (traceMap f).val x = f.val (-x) + f.val x := by
  simp only [traceMap,LinearMap.add_apply,LinearMap.id_apply,Submodule.coe_add,
    Pi.add_apply,reflect_val]

def multiply (f : Test k I P) (m : (I → P) → k) (h : IsLocallyConstant m) : Test k I P :=
  ⟨m * f.val,h.mul f.property.1,f.property.2.of_isClosed_subset
    ((h.mul f.property.1).isOpen_fiber 0).isClosed_compl
    (Function.support_mul_subset_right m f.val)⟩

variable [CharZero P] [CharP k 2]

theorem trace_zero (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))
    (nt : ∃ t, ψ (.ofAdd t) ≠ 1) (f : Test k I P) (even : ∀ x, f.val (-x) = f.val x)
    (zero : f.val 0 = 0) : f ∈ traceMap.range := by
  let W := (traceMap (k := k) (P := P) (I := I)).range.map (testFunctions k (I → P)).subtype
  have sep : Generation.Separates W := by
    apply Projection.shear_separates ψ nt
    intro a i j
    let m (x : I → P) := (ψ (.ofAdd (a * (x i * x j))) : k)
    have h : IsLocallyConstant m := (lc.comp Units.val).comp_continuous
      (continuous_const.mul ((continuous_apply i).mul (continuous_apply j)))
    refine ⟨h,?_⟩
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    refine ⟨_,⟨multiply g m h,rfl⟩,?_⟩
    funext x
    simp only [Submodule.subtype_apply,trace_val,multiply,Pi.mul_apply,m,Pi.neg_apply,
      neg_mul_neg,mul_add]
  have mem : f.val ∈ W := by
    apply Generation.patch sep f.property.1 f.property.2 even
    intro x hx
    have ne : x ≠ -x := by
      intro e
      have z : (2:P) • x = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e
      exact hx (((smul_eq_zero.mp z).resolve_left (by norm_num)) ▸ zero)
    obtain ⟨m,d,h,ne,_,_⟩ :=
      multipliers lc nt LinearMap.id (by intros; rfl) x (-x) ne
    let g := multiply f m h
    refine ⟨(traceMap g).val,⟨_,⟨g,rfl⟩,rfl⟩,(traceMap g).property.1,
      (traceMap g).property.2,fun y => by rw [trace_val,trace_val,neg_neg,add_comm],?_⟩
    rw [trace_val]
    change m (-x) * f.val (-x) + m x * f.val x ≠ 0
    rw [even]
    exact fun e => ne (mul_right_cancel₀ hx (CharTwo.add_eq_zero.mp e).symm)
  obtain ⟨g,hg,e⟩ := mem
  exact (show g = f from Subtype.ext e) ▸ hg

end
end ACSP.Sp.Parameter
