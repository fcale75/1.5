import ACSP.PrimeInvariance
import ACSP.InvariantLocalOrder

/-! # Centrality modulo the closed commutator

A perfect dense group which fixes every character of prime order
fixes every finite character. These separate points of the profinite
abelianization. This argument does not use a metaplectic calculation.
-/
namespace ACSP.Kernel
open Topology
attribute [local instance] action
noncomputable section

theorem fixed_abelian {R E C : Type} [Group R] [Group.IsPerfect R]
    [Group E] [TopologicalSpace E] [Group C] [TopologicalSpace C] [NonarchimedeanGroup C]
    [CompactSpace C] [MulDistribMulAction E C] [ContinuousSMul E C]
    (j : R →* E) (dj : DenseRange j)
    (vanish : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters E C (ZMod ℓ)) :
    ∀ (g : E) (x : C), q C (g • x) = q C x := by
  let : MulDistribMulAction R C := MulDistribMulAction.compHom C j
  have : ContinuousConstSMul R C :=
    ⟨fun g => show Continuous (fun x : C => j g • x) from continuous_const_smul (j g)⟩
  have : ContinuousConstSMul R (Ab C) := Kernel.induced_continuous
  have : T2Space (Ab C) := Kernel.hausdorff
  have : NonarchimedeanAddGroup (Ab C) := Kernel.open_basis
  have prime : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters R C (ZMod ℓ) := by
    intro ℓ hp f add lc g c
    exact vanish ℓ hp f add lc (j g) c
  have modp := Kernel.fixed_on_quotient prime
  intro g x
  apply Additive.ofMul.injective
  apply sub_eq_zero.mp
  by_contra nz
  obtain ⟨f,lc,nf⟩ := Characters.separate nz
  have inv := Characters.all_fixed R (Characters.prime_of_mod_p R modp) f lc
  let χ := fun y : C => f (Additive.ofMul (Kernel.q C y))
  have localχ : IsLocallyConstant χ := lc.comp_continuous
    (show Continuous (fun z : C => Additive.ofMul (Kernel.q C z)) from QuotientGroup.continuous_mk)
  have fixed (g : E) (y : C) : χ (g • y) = χ y := by
    have cl : IsClosed {t : E | χ (t • y) = χ y} :=
      (localχ.comp_continuous (continuous_id.smul continuous_const)).isClosed_fiber _
    exact dj.induction_on g cl
      (fun r => inv r (Additive.ofMul (Kernel.q C y)))
  exact nf ((map_sub f _ _).trans (sub_eq_zero.mpr (fixed g x)))

end
end ACSP.Kernel

namespace ACSP.Arithmetic
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {R G : Type} [Group R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] {ρ : R →* G} {U : OpenSubgroup G}

theorem PrimeInvariance.central (h : PrimeInvariance ρ U) (cp : IsCompact (U : Set G)) :
    ∀ (g : GroupOf ρ U) (x : (p ρ U).ker), q _ (g • x) = q _ x := by
  have := h.perfect
  have := compact_kernel ρ U cp
  have := open_basis (p ρ U).ker
  apply fixed_abelian (j ρ U) (rational_dense _ _)
  intro ℓ hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact prime_of_vanishing ℓ (h.prime ℓ)

end ACSP.Arithmetic
