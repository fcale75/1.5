import ACSP.MilnorRealRectangle

/-! # Extending summation on finite families of signs

The extension need not be continuous. It is used only to define
a splitting on the discrete rational group.
-/
namespace ACSP.Milnor
noncomputable section
open Kernel Kubota Hecke Filter
variable {ι : Type}

def signMap : ZMod 2 →+ Kernel.Circle where
  toFun x := angle (Multiplicative.ofAdd x)
  map_zero' := angle_one
  map_add' _ _ := angle_mul _ _

theorem sign_bit {x : Kernel.Circle} (two : x+x = 0) : signMap (bit x) = x := by
  rcases zero_or_half two with rfl|rfl
  · rw [bit_zero.mpr rfl,map_zero]
  have e : bit half = 1 := by
    have t := congrArg Multiplicative.toAdd (angle_parity (Multiplicative.ofAdd 1))
    change bit (angle (Multiplicative.ofAdd 1)) = 1 at t
    rwa [angle,ite_eq_right (by decide : (Multiplicative.ofAdd (1:ZMod 2)) ≠ 1)] at t
  rw [e]
  change angle (Multiplicative.ofAdd 1) = half
  unfold angle
  exact ite_eq_right (by decide : (Multiplicative.ofAdd (1:ZMod 2)) ≠ 1)

theorem extend_sum (ι : Type) :
    ∃ S : (ι → ZMod 2) →+ ZMod 2, ∀ f, Function.HasFiniteSupport f → S f = ∑ᶠ i, f i := by
  let T : Submodule (ZMod 2) (ι → ZMod 2) := {
    carrier := {f | Function.HasFiniteSupport f}
    zero_mem' := by simp [Function.HasFiniteSupport]
    add_mem' := fun hx hy => Function.HasFiniteSupport.add hx hy
    smul_mem' := by
      intro a x hx
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl|rfl
      · simp [Function.HasFiniteSupport]
      rwa [one_smul] }
  let f : T →ₗ[ZMod 2] ZMod 2 := {
    toFun x := ∑ᶠ i, x.val i
    map_add' := fun x y => finsum_add_distrib x.property y.property
    map_smul' := by
      intro a x
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) a with rfl|rfl <;> simp }
  obtain ⟨S,e⟩ := f.exists_extend
  exact ⟨S.toAddMonoidHom,fun f h => DFunLike.congr_fun e (⟨f,h⟩ : T)⟩

theorem sum_bits (f : ι → Kernel.Circle) (two : ∀ i, f i + f i = 0)
    (fin : Function.HasFiniteSupport f)
    (S : (ι → ZMod 2) →+ ZMod 2)
    (ext : ∀ a, Function.HasFiniteSupport a → S a = ∑ᶠ i, a i) :
    signMap (S (fun i => bit (f i))) = ∑ᶠ i, f i := by
  have sub : Function.support (fun i => bit (f i)) ⊆ Function.support f :=
    fun _ h => mt bit_zero.mpr h
  rw [ext _ (fin.subset sub),finsum_eq_sum f fin,
    finsum_eq_sum_of_support_subset _ (sub.trans (by exact fun i hi => fin.mem_toFinset.mpr hi)),
    map_sum]
  exact Finset.sum_congr rfl fun i _ => sign_bit (two i)

end
end ACSP.Milnor
