import ACSP.ThetaOrbit
import ACSP.ThetaPatch

/-!
# Cyclicity for the Schrödinger representation

A nonzero test function gives a nonzero value at any desired point
after translation. Multiplication by linear characters then cuts
out arbitrary compact open subsets of the support.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k P I : Type} [Field k] [Field P] [TopologicalSpace P] [IsTopologicalRing P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    (lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a)))

abbrev op (v : Vec I P) := S lc v 0

def phase (ψ : Multiplicative P →* kˣ) (m n : Vec I P) := ψ (.ofAdd (form n m / 2))

variable [CharZero P]

theorem law : Theta.Law (phase ψ) (op lc (I := I)) := by
  constructor
  · intro f
    have z : (0 : Vec I P) = Sum.elim (0 : I → P) (0 : I → P) := by ext (i|i) <;> rfl
    apply Subtype.ext
    funext x
    unfold op
    rw [z,apply_pair]
    simp
  intro m n f
  unfold op
  rw [← LinearEquiv.mul_apply,product,zero_add]
  apply Subtype.ext
  funext x
  obtain ⟨u,y,eq⟩ := Sp.split (m+n)
  rw [eq,apply_pair,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,apply_pair,
    zero_add,zero_add,ofAdd_add,map_mul,Units.val_mul,mul_assoc,phase]

theorem cyclic (nt : ∃ t, ψ (.ofAdd t) ≠ 1) {φ : Test k I P} (nz : φ ≠ 0) :
    Theta.Cyclic (op lc) φ := by
  let V := Submodule.span k (Set.range fun m => op lc m φ)
  let W := V.map (testFunctions k (I → P)).subtype
  have stable (n : Vec I P) (f : Test k I P) (hf : f ∈ V) : op lc n f ∈ V := by
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨m,rfl⟩ := h
      rw [(law lc).mul]
      exact V.smul_mem _ (Submodule.subset_span ⟨n+m,rfl⟩)
    | zero => rw [map_zero]; exact V.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact V.add_mem ha hb
    | smul a b _ hb => rw [map_smul]; exact V.smul_mem a hb
  have sep : ∀ x y, x ≠ y → ∃ m, Projection.Acts W m ∧ m x ≠ m y := by
    intro x y ne
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    obtain ⟨t,ht⟩ := nt
    let u : I → P := Pi.single i (t / (x i - y i))
    have dif : u ⬝ᵥ x - u ⬝ᵥ y = t := by
      rw [← dotProduct_sub,single_dotProduct,Pi.sub_apply,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    refine ⟨fun z => (ψ (.ofAdd (u ⬝ᵥ z)) : k),
      ⟨(lc.comp Units.val).comp_continuous (continuous_const.dotProduct continuous_id),?_⟩,?_⟩
    · rintro _ ⟨f,hf,rfl⟩
      refine ⟨_,stable (Sum.elim u 0) f hf,?_⟩
      funext z
      simp [op,apply_pair]
    · intro eq
      have e : ψ (.ofAdd (u ⬝ᵥ x)) = ψ (.ofAdd (u ⬝ᵥ y)) := Units.ext eq
      apply ht
      rw [← dif,sub_eq_add_neg,ofAdd_add,ofAdd_neg,map_mul,map_inv,e,mul_inv_cancel]
  obtain ⟨t,ht⟩ := Function.ne_iff.mp (show φ.val ≠ 0 from fun h => nz (Subtype.ext h))
  apply top_unique
  intro f _
  have mem : f.val ∈ W := by
    apply Theta.patch sep f.property.1 f.property.2
    intro x _
    let g := op lc (Sum.elim 0 (x-t)) φ
    refine ⟨g.val,⟨g,Submodule.subset_span ⟨_,rfl⟩,rfl⟩,g.property.1,g.property.2,?_⟩
    simpa [g,op,apply_pair] using ht
  obtain ⟨g,hg,e⟩ := mem
  exact (show g = f from Subtype.ext e) ▸ hg

end
end ACSP.Sp.Parameter
