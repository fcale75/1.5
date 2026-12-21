import ACSP.FrameMultiplication
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Restriction to the second factor over each point of the first

In the Künneth description the family of restrictions is a finite sum
of sections of the first bundle times fixed second-factor classes. -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X W Z : Type} [Field k] [AddCommGroup X] [AddCommGroup W] [Module k W]
    [AddCommGroup Z] [Module k Z] {R : LocalFunctions k X} {F : Frame k X}

structure Slices (R : LocalFunctions k X) (F : Frame k X) (Z W : Type)
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W] where
  second : Submodule k W
  nz : ∃ w ∈ second, w ≠ 0
  res : Z →ₗ[k] (X → W)
  inj : Function.Injective res
  image : LinearMap.range res = Submodule.span k
    {v | ∃ (s : R.sections F) (w : W), w ∈ second ∧ v = fun x => s.val x • w}

namespace Slices
variable (S : Slices R F Z W)

theorem contract (v : Z) (f : W →ₗ[k] k) :
    (fun x => f (S.res v x)) ∈ R.sections F := by
  have mem : S.res v ∈ LinearMap.range S.res := ⟨v,rfl⟩
  rw [S.image] at mem
  generalize S.res v = b at mem ⊢
  induction mem using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,w,_,rfl⟩ := ha
    convert (R.sections F).smul_mem (f w) s.property using 1
    ext x
    simp [mul_comm]
  | zero => simp only [Pi.zero_apply,map_zero]; exact (R.sections F).zero_mem
  | add a b _ _ ha hb =>
    convert (R.sections F).add_mem ha hb using 1
    ext x
    simp
  | smul a b _ hb =>
    convert (R.sections F).smul_mem a hb using 1
    ext x
    simp

theorem pure (w : W) (hw : w ∈ S.second) (s : R.sections F) :
    ∃ v, S.res v = fun x => s.val x • w := by
  change (fun x => s.val x • w) ∈ LinearMap.range S.res
  rw [S.image]
  exact Submodule.subset_span ⟨s,w,hw,rfl⟩

def insert (w : W) (hw : w ∈ S.second) : R.sections F →ₗ[k] Z where
  toFun s := (S.pure w hw s).choose
  map_add' s t := by
    apply S.inj
    rw [map_add,(S.pure w hw _).choose_spec,(S.pure w hw _).choose_spec,
      (S.pure w hw _).choose_spec]
    ext x
    simp [add_smul]
  map_smul' a s := by
    apply S.inj
    rw [map_smul,(S.pure w hw _).choose_spec,(S.pure w hw _).choose_spec]
    ext x
    simp [mul_smul]

theorem restrict_insert (w : W) (hw : w ∈ S.second) (s : R.sections F) (x : X) :
    S.res (S.insert w hw s) x = s.val x • w :=
  congrFun (S.pure w hw s).choose_spec x

include S in
theorem finite [FiniteDimensional k Z] : FiniteDimensional k (R.sections F) := by
  obtain ⟨w,hw,nw⟩ := S.nz
  apply FiniteDimensional.of_injective (S.insert w hw)
  intro s t h
  refine Subtype.ext (funext (fun x => smul_left_injective k nw ?_))
  change s.val x • w = t.val x • w
  rw [← S.restrict_insert w hw s,← S.restrict_insert w hw t,h]

theorem regular {a : X} {c : X → kˣ} {g : Z → Z}
    (free : ∀ x, ∃ s : R.sections F, s.val x ≠ 0)
    (act : ∀ v x, S.res (g v) x = (c x).val • S.res v (x+a)) :
    R.RegularChange (move F a) F c := by
  obtain ⟨w,hw,nw⟩ := S.nz
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k nw
  intro x
  obtain ⟨s,hs⟩ := free (x+a)
  apply R.cancel x _ _ ((R.shift s a).property x)
    (mul_ne_zero (move F a x x).ne_zero hs)
  convert S.contract (g (S.insert w hw s)) f x using 1
  ext y
  change (move F a x y).val * s.val (y+a) * (F x y * c y / move F a x y).val =
    (F x y).val * f (S.res (g (S.insert w hw s)) y)
  rw [act,S.restrict_insert,map_smul,map_smul,hf,smul_eq_mul,smul_eq_mul,mul_one,
    mul_right_comm,← Units.val_mul,mul_div_cancel,Units.val_mul,mul_assoc]

end Slices
end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
