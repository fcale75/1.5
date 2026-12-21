import ACSP.SignedCocycle

/-! # One reflection and a nonzero translation generate infinitely many characters -/
namespace ACSP.Arithmetic.Dihedral
open Topology Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section


variable {E G : Type} [Group E] [Group G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]
    (π : E →* G) (onto : Function.Surjective π) (op : IsOpenMap π)
    (trivial : ∀ {B : Type} [Group B] [Finite B] (f : G →* B),
      IsClosed (f.ker : Set G) → ∀ x, f x = 1)
    (perf : Dense (commutator E : Set E))

variable {κ : π.ker →* ℤˣ} {r : ℕ} [Fact r.Prime] [Fact (2 < r)]

open scoped commutatorElement

include onto op trivial perf in
theorem infinite_translations [CompactSpace κ.ker]
    (inv : ∀ (g : E) (c : π.ker), κ (g • c) = κ c)
    (s : π.ker) (negative : κ s = -1)
    (b : cocycles κ r) (n : κ.ker) (move : b.val n.val = 1) :
    Infinite (translations κ r).range := by
  have ct : ContinuousSMul E π.ker := Kernel.conjugation_continuous _
  let act : MulDistribMulAction E κ.ker := {
    smul := fun g x => ⟨g • x.val,MonoidHom.mem_ker.mpr
      ((inv g x.val).trans (MonoidHom.mem_ker.mp x.property))⟩
    one_smul := fun x => Subtype.ext (one_smul E x.val)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.val)
    smul_one := fun g => Subtype.ext (smul_one g : g • (1 : π.ker) = 1)
    smul_mul := fun g x y => Subtype.ext (smul_mul' g x.val y.val) }
  have : ContinuousSMul E κ.ker := ⟨((continuous_fst : Continuous (Prod.fst : E × κ.ker → E)).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let ρ := onV E κ.ker (ZMod r)
  have ab (a d : π.ker) (f : V κ.ker (ZMod r)) :
      ρ a.val (ρ d.val f) = ρ d.val (ρ a.val f) := by
    have mem : ⁅a,d⁆ ∈ κ.ker := by
      rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
    let z : κ.ker := ⟨⁅a,d⁆,mem⟩
    have e : ρ ⁅a.val,d.val⁆ = 1 := by
      apply LinearEquiv.ext
      intro χ
      exact Subtype.ext (funext fun x => at_conj χ z⁻¹ x)
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at e
    exact DFunLike.congr_fun e f
  let χ := translations κ r b
  constructor
  intro fin
  have small : (Set.range (fun g => ρ g χ)).Finite := by
    apply (Set.toFinite ((translations κ r).range : Set (V κ.ker (ZMod r)))).subset
    rintro _ ⟨g,rfl⟩
    let y : cocycles κ r := ⟨fun c => b.val (g⁻¹ • c),fun c d => by
      simp only [smul_mul',b.property.1,inv],
      b.property.2.comp_continuous (continuous_const_smul g⁻¹)⟩
    exact ⟨y,rfl⟩
  have fixed := finite_orbit_fixed π onto op trivial perf χ ab small s.val⁻¹
  have eq := congrArg (fun f : V κ.ker (ZMod r) => f.val n) fixed
  rw [onV_apply,inv_inv] at eq
  change b.val (s*n.val*s⁻¹) = b.val n.val at eq
  rw [conjugate,negative,move] at eq
  exact ZMod.neg_one_ne_one (n := r) (by simpa [Units.smul_def] using eq)

end
end ACSP.Arithmetic.Dihedral
