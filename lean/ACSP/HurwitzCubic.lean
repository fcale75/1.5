import ACSP.HurwitzPresentation
import ACSP.CentralRestriction
import Mathlib.Algebra.CharP.Two

/-!
# Cubic twists for the projective Hurwitz presentation

Two affine maps with the same nontrivial cubic multiplier have
cube one. Their quotient is a translation, hence has square one.
Thus any pair of values on A and B defines a cocycle.
-/
namespace ACSP.Hurwitz.Words
open Presentation groupCohomology Module
noncomputable section
variable {k : Type} [Field k] [CharP k 2] (V : Rep.{0} k H)
    (z : k) (root : z^2 + z + 1 = 0)
    (mult : ∀ i : Gen, ∀ v : V, V.ρ (PresentedGroup.of i) v = z • v)

include root mult in
omit [CharP k 2] in
theorem affine_cube (x : Gen → V) (i : Gen) :
    asPerm V (letters V x i) ^ 3 = 1 := by
  have h : z^3 = 1 := by
    rw [show z^3 = (z - 1) * (z^2 + z + 1) + 1 by ring,root,mul_zero,zero_add]
  ext v
  change V.ρ (PresentedGroup.of i) (V.ρ (PresentedGroup.of i)
    (V.ρ (PresentedGroup.of i) v + x i) + x i) + x i = v
  have e : z^2 • x i + z • x i + x i = 0 := by
    simpa only [add_smul,one_smul,zero_smul] using congrArg (fun a : k => a • x i) root
  simp only [mult,smul_add,← mul_smul]
  rw [← sq,show z * z^2 = z^3 by ring,h,one_smul]
  exact (show v + z ^ 2 • x i + z • x i + x i = v + (z ^ 2 • x i + z • x i + x i)
    by abel).trans (by rw [e,add_zero])

include mult in
theorem affine_translation (x : Gen → V) (i j : Gen) :
    (asPerm V (letters V x j) * (asPerm V (letters V x i))⁻¹) ^ 2 = 1 := by
  let a := asPerm V (letters V x i)
  let b := asPerm V (letters V x j)
  have e (v : V) : (b * a⁻¹) v = v + (x j - x i) := by
    obtain ⟨u,rfl⟩ := a.surjective v
    rw [Equiv.Perm.mul_apply,show a⁻¹ (a u) = u from a.symm_apply_apply u]
    change V.ρ (PresentedGroup.of j) u + x j = V.ρ (PresentedGroup.of i) u + x i + _
    rw [mult,mult]
    abel
  change (b * a⁻¹) ^ 2 = 1
  ext v
  have two : (2:k) = 0 := by simpa using CharP.cast_eq_zero k 2
  rw [sq,Equiv.Perm.mul_apply,e,e,add_assoc,← two_smul k,two,zero_smul,add_zero]
  rfl

include mult root in
theorem cubic_equations : equations V = 0 := by
  apply LinearMap.ext
  intro x
  let f := (asPerm V).comp (FreeGroup.lift (letters V x))
  have eq (i : Gen) : f (FreeGroup.of i) = asPerm V (letters V x i) := by
    unfold f
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  have all := (satisfies _ _ f (eq false) (eq true)).mpr
    (triangle_relations (affine_cube V z root mult x false)
      (affine_cube V z root mult x true) (affine_translation V z mult x false true))
  funext r
  change (FreeGroup.lift (letters V x) r.val).vec = 0
  rw [← perm_zero]
  exact DFunLike.congr_fun (all r.val r.property) (0 : V)

include mult root in
theorem cubic_dimension [FiniteDimensional k V] :
    finrank k (H1 V) = finrank k V := by
  have ne : z ≠ 1 := by
    intro e
    rw [e,one_pow,CharTwo.add_self_eq_zero,zero_add] at root
    exact one_ne_zero root
  have h := two_generators V (by decide) (by
    intro v hv
    have e := hv false
    rw [mult] at e
    exact (smul_eq_zero.mp (show (z - 1) • v = 0 by
      rw [sub_smul,one_smul,e,sub_self])).resolve_left (sub_ne_zero.mpr ne))
  rw [cubic_equations V z root mult,LinearMap.range_zero,finrank_bot,add_zero] at h
  exact h

omit [CharP k 2] in
theorem cube_scalar (r : z^2 + z + 1 = 0) : z^3 = 1 := by
  rw [show z^3 = (z-1)*(z^2+z+1)+1 by ring,r,mul_zero,zero_add]

def character (z : k) (r : z^2 + z + 1 = 0) : H →* k where
  toFun g := z ^ (cubic g).toAdd.val
  map_one' := by rw [map_one]; exact pow_zero _
  map_mul' g h := by
    rw [map_mul,toAdd_mul,ZMod.val_add,← pow_add]
    let m := (cubic g).toAdd.val + (cubic h).toAdd.val
    have e := congrArg (fun n : ℕ => z ^ n) (Nat.mod_add_div m 3)
    rw [pow_add,pow_mul,cube_scalar z r,one_pow,mul_one] at e
    exact e

def twist (z : k) (r : z^2 + z + 1 = 0) : Rep.{0} k H :=
  Rep.of (show Representation k H k from
    { toFun := fun g => character z r g • LinearMap.id
      map_one' := by rw [map_one,one_smul]; rfl
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        simp only [map_mul,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.id_apply,
          mul_smul] })

omit [CharP k 2] in
theorem twist_apply (r : z^2 + z + 1 = 0) (g : H) (v : k) :
    (twist z r).ρ g v = (z ^ (cubic g).toAdd.val) • v := rfl

include root in
theorem cubic_line : finrank k (H1 (twist z root)) = 1 := by
  let : FiniteDimensional k (twist z root) := (inferInstance : FiniteDimensional k k)
  have h := cubic_dimension (twist z root) z root (by
    intro i v
    change (z ^ (cubic (PresentedGroup.of i)).toAdd.val) • (v : k) = z • (v : k)
    rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one])
  exact h.trans (finrank_self k)

include root in
theorem invariant_line (N : Subgroup H) [N.Normal] (level : N ≤ cubic.ker)
    (s : H) (central : ∀ g, s*g*s⁻¹*g⁻¹ ∈ N) (gen : cubic s = unit) :
    finrank k (CentralRestriction.equivariant (twist z root) N) = 1 := by
  have triv (n : N) (v : twist z root) : (twist z root).ρ n.val v = v := by
    change z ^ (cubic n.val).toAdd.val • (v : k) = v
    rw [MonoidHom.mem_ker.mp (level n.property)]
    change z ^ (0:ℕ) • (v : k) = v
    rw [pow_zero,one_smul]
  have ne : z ≠ 1 := by
    intro e
    rw [e,one_pow,CharTwo.add_self_eq_zero,zero_add] at root
    exact one_ne_zero root
  have scale (v : twist z root) : (twist z root).ρ s v = z • v := by
    change z ^ (cubic s).toAdd.val • (v : k) = z • (v : k)
    rw [gen,show unit.toAdd.val = 1 from rfl,pow_one]
  rw [← (CentralRestriction.restriction triv s central z ne scale).finrank_eq]
  exact cubic_line z root

theorem no_additive_character (f : H → k)
    (add : ∀ x y, f (x*y) = f x + f y) (g : H) : f g = 0 := by
  let a : H →* Multiplicative k :=
    { toFun := fun x => .ofAdd (f x)
      map_one' := by
        have e := add 1 1
        rw [one_mul] at e
        exact congrArg Multiplicative.ofAdd (add_left_cancel ((add_zero _).trans e)).symm
      map_mul' x y := congrArg Multiplicative.ofAdd (add x y) }
  have h := abelian_values a
  have sqb : a B ^ 2 = 1 := by
    rw [sq]
    exact congrArg Multiplicative.ofAdd (CharTwo.add_self_eq_zero (f B))
  have b : a B = 1 := by
    have e := h.2
    rwa [pow_succ,sqb,one_mul] at e
  have e : a = 1 := by
    apply PresentedGroup.ext
    intro i
    cases i
    · exact h.1.trans b
    exact b
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e g)

end
end ACSP.Hurwitz.Words
