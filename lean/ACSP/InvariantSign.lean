import ACSP.CircleSign
import ACSP.Vanishing

/-!
# The invariant characters in Proposition 3.1

Assume the invariant continuous characters to the real circle have
cardinality two. Recover the unique nontrivial sign and the factorization
of every invariant locally constant character through it.
-/
namespace ACSP.Kernel
open Topology Characters
noncomputable section
variable {C E : Type*} [Group C] [Group E] [TopologicalSpace C]
    [MulDistribMulAction E C]

def circleCharacters (E C : Type*) [Group C] [Group E] [TopologicalSpace C]
    [MulDistribMulAction E C] : Set (C → Circle) :=
  {f | (∀ x y, f (x*y) = f x + f y) ∧ Continuous f ∧ ∀ (g : E) x, f (g • x) = f x}

theorem zero_circle : (0 : C → Circle) ∈ circleCharacters E C :=
  ⟨by simp,continuous_const,by simp⟩

theorem other_character (card : (circleCharacters E C).ncard = 2) :
    ∃ f ∈ circleCharacters E C, f ≠ 0 ∧ ∀ h ∈ circleCharacters E C, h = 0 ∨ h = f := by
  obtain ⟨f,g,ne,eq⟩ := Set.ncard_eq_two.mp card
  have z := zero_circle (E := E) (C := C)
  rw [eq] at z ⊢
  rcases Set.mem_insert_iff.mp z with h | h
  · subst f
    exact ⟨g,by simp,Ne.symm ne,fun _ hx => Set.mem_insert_iff.mp hx⟩
  have e : (0 : C → Circle) = g := h
  subst g
  exact ⟨f,by simp,ne,fun _ hx => (Set.mem_insert_iff.mp hx).symm⟩

theorem invariant_sign (card : (circleCharacters E C).ncard = 2) :
    ∃ κ : C →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      (∀ (g : E) x, κ (g • x) = κ x) ∧ Metaplectic E κ := by
  obtain ⟨f,⟨add,cont,inv⟩,ne,unique⟩ := other_character card
  have twice : f + f ∈ circleCharacters E C := by
    refine ⟨?_,cont.add cont,?_⟩
    · intro x y
      simp only [Pi.add_apply,add]
      abel
    intro g x
    simp only [Pi.add_apply,inv]
  have two : f + f = 0 := (unique _ twice).resolve_right fun e =>
    ne (add_left_cancel (e.trans (add_zero f).symm))
  have val (x : C) : f x + f x = 0 := congrFun two x
  have loc := locally_constant_sign cont val
  have one : f 1 = 0 := add_left_cancel (a := f 1) (by rw [← add,mul_one,add_zero])
  let κ : C →* Multiplicative (ZMod 2) :=
    { toFun x := Multiplicative.ofAdd (bit (f x))
      map_one' := congrArg Multiplicative.ofAdd (bit_zero.mpr one)
      map_mul' x y := congrArg Multiplicative.ofAdd ((congrArg bit (add x y)).trans
        (bit_add (val x) (val y))) }
  refine ⟨κ,(loc.comp (fun z => Multiplicative.ofAdd (bit z))).continuous,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp ne
    have eq : κ x = Multiplicative.ofAdd (1 : ZMod 2) := by
      change f x ≠ 0 at hx
      change Multiplicative.ofAdd (bit (f x)) = _
      simp [bit,hx]
    intro a
    have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h a.toAdd with e | e
    · exact ⟨1,(map_one κ).trans (congrArg Multiplicative.ofAdd e.symm)⟩
    exact ⟨x,eq.trans (congrArg Multiplicative.ofAdd e.symm)⟩
  · intro g x
    exact congrArg (fun z => Multiplicative.ofAdd (bit z)) (inv g x)
  intro h hom lc fixed x hx
  have mem : toCircle ∘ h ∈ circleCharacters E C := by
    refine ⟨?_,(lc.comp toCircle).continuous,?_⟩
    · intro a b
      simp only [Function.comp_apply,hom,map_add]
    intro g a
    simp only [Function.comp_apply,fixed]
  have zero : f x = 0 := bit_zero.mp (congrArg Multiplicative.toAdd hx)
  apply toCircle_injective
  rw [map_zero]
  rcases unique _ mem with h0 | hf
  · exact congrFun h0 x
  exact (congrFun hf x).trans zero

theorem abelianization_from_circle {Γ : Type*} [Group Γ] [Group.IsPerfect Γ]
    [NonarchimedeanGroup C] [CompactSpace C] [TopologicalSpace E] [ContinuousSMul E C]
    (j : Γ →* E) (dense : DenseRange j) (card : (circleCharacters E C).ncard = 2)
    (vanish : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), ∀ x : X E C k, x = 0) :
    ∃ e : Ab C ≃ₜ+ ZMod 2,
      ∀ (g : E) (x : C), e (Additive.ofMul (q C (g • x))) = e (Additive.ofMul (q C x)) := by
  obtain ⟨κ,c,s,inv,met⟩ := invariant_sign card
  obtain ⟨e,h⟩ := iso_of_vanishing j dense κ c s met vanish
  exact ⟨e,fun g x => by rw [h,h,inv]⟩

end
end ACSP.Kernel
