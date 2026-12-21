import ACSP.SliceSections
import ACSP.ProductLifts

/-! # Products and the theta action from restriction to the fibers -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions.Slices
noncomputable section
open Inversion Sp
variable {k X W H Z X₀ : Type} [Field k] [AddCommGroup X] [AddCommGroup W] [Module k W]
    [AddCommGroup H] [Module k H] [AddCommGroup Z] [Module k Z] [AddCommGroup X₀]
    {R : LocalFunctions k X} {F : Frame k X} {j : OddIndex} {L : OddLevel k Z}
    (S : R.Slices F L.space W) (i : H →ₗ[k] W) (mem : ∀ z, i z ∈ S.second)

def products : H →ₗ[k] R.sections F →ₗ[k] L.space where
  toFun z := S.insert (i z) (mem z)
  map_add' z t := by
    apply LinearMap.ext
    intro s
    apply S.inj
    funext x
    rw [LinearMap.add_apply,map_add S.res,Pi.add_apply,S.restrict_insert,S.restrict_insert,
      S.restrict_insert,map_add,smul_add]
  map_smul' a z := by
    apply LinearMap.ext
    intro s
    apply S.inj
    funext x
    simp only [RingHom.id_apply,LinearMap.smul_apply,map_smul,Pi.smul_apply,S.restrict_insert]
    exact smul_comm _ _ _

theorem eval_products (z : H) (s : R.sections F) (x : X) :
    S.res (S.products i mem z s) x = s.val x • i z :=
  S.restrict_insert (i z) (mem z) s x

theorem acts {T : OddTorsion L X₀ j} {inc : X →+ X₀}
    (free : ∀ x, ∃ s : R.sections F, s.val x ≠ 0) {a : X} {g : L.T}
    (hg : T.label (.ofMul (L.E.q g)) = inc a)
    (shift : ∀ x, ∃ b : kˣ, ∀ v, S.res (L.ρ g v) x = b.val • S.res v (x+a)) :
    ActsOnProduct T inc (S.products i mem) a := by
  choose c hc using shift
  have h : R.RegularChange (move F a) F c :=
    S.regular (g := L.ρ g) free (fun v x => hc x v)
  refine ⟨c,h,g,hg,fun z u => S.inj (funext (fun x => ?_))⟩
  rw [hc,S.eval_products,S.eval_products]
  change (c x).val • u.val (x+a) • i z = ((c x).val * u.val (x+a)) • i z
  rw [mul_smul]

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions.Slices
