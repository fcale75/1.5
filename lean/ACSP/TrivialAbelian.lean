import ACSP.CentralKernel
import ACSP.InvariantCharacters

/-! # Finiteness without a prescribed metaplectic sign

Once every character in prime characteristic is invariant, perfectness
forces the same for all finite characters. If the metaplectic kernel is
trivial, transgression kills all of them.
-/
namespace ACSP.Arithmetic
open Kernel Topology
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
section
attribute [local instance] Kernel.action
noncomputable section
private theorem ab_zero {R E C : Type} [Group R] [Group.IsPerfect R]
    [Group E] [TopologicalSpace E] [Group C] [TopologicalSpace C] [NonarchimedeanGroup C]
    [CompactSpace C] [MulDistribMulAction E C] [ContinuousSMul E C]
    (j : R →* E) (dj : DenseRange j)
    (vanish : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters E C (ZMod ℓ))
    (zero : ∀ f : circleCharacters E C, ∀ x, f.val x = 0) :
    ∀ a : Ab C, a = 0 := by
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
  have kill (a : Ab C) : a = 0 := by
    by_contra nz
    obtain ⟨f,lc,nf⟩ := Characters.separate nz
    have inv := Characters.all_fixed R (Characters.prime_of_mod_p R modp) f lc
    obtain ⟨x,rfl⟩ := Kernel.q_surject a
    let χ := fun y : C => f (Additive.ofMul (Kernel.q C y))
    have localχ : IsLocallyConstant χ := lc.comp_continuous
      (show Continuous (fun z : C => Additive.ofMul (Kernel.q C z)) from QuotientGroup.continuous_mk)
    have fixed (g : E) (y : C) : χ (g • y) = χ y := by
      have cl : IsClosed {t : E | χ (t • y) = χ y} :=
        (localχ.comp_continuous (continuous_id.smul continuous_const)).isClosed_fiber _
      exact dj.induction_on g cl
        (fun r => inv r (Additive.ofMul (Kernel.q C y)))
    let f' : circleCharacters E C :=
      ⟨fun y => toCircle (χ y),fun y z => by simp only [χ,map_mul,ofMul_mul,map_add],
        (localχ.comp toCircle).continuous,fun g y => congrArg toCircle (fixed g y)⟩
    exact nf (toCircle_injective ((zero f' x).trans
      (map_zero toCircle).symm))
  exact kill

end

variable {R G : Type} [Group R] [Group G] [Group.IsPerfect R] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    (ρ : R →* G) (U : OpenSubgroup G) (cp : IsCompact (U : Set G))
    (dense : DenseRange ρ)
local notation "C" => MonoidHom.ker (p ρ U)
local notation "E" => GroupOf ρ U

omit [SecondCountableTopology G] [T2Space G] in
theorem abelian_of_invariant_bound
    (vanish : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), ∀ x : X E C k, x = 0)
    (bound : (circleCharacters E C).ncard ∣ 2) :
    Nat.card (Ab (congruence ρ U cp).ker) = (circleCharacters E C).ncard ∧
      Finite (Ab (congruence ρ U cp).ker) ∧
      ((circleCharacters E C).ncard = 2 → Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2)) := by
  have := compact_kernel ρ U cp
  have := open_basis C
  let e := abEquiv (kernelEquiv ρ U cp)
  rcases (Nat.dvd_prime Nat.prime_two).mp bound with one|two
  · rw [one]
    rw [← Nat.card_coe_set_eq] at one
    have prime : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters E C (ZMod ℓ) := by
      intro ℓ hp
      obtain ⟨k,_,_,z⟩ := vanish ℓ hp
      exact prime_of_vanishing ℓ z
    have trivial (f : circleCharacters E C) (x : C) : f.val x = 0 := by
      have eq := (Nat.card_eq_one_iff_unique.mp one).1.elim f ⟨0,zero_circle⟩
      exact congrFun (congrArg Subtype.val eq) x
    have kill := ab_zero («C» := C) («E» := E) (j ρ U) (rational_dense ρ (cosetAction ρ U))
      prime trivial
    have sub : Subsingleton (Ab (congruence ρ U cp).ker) :=
      ⟨fun a b => e.injective ((kill (e a)).trans (kill (e b)).symm)⟩
    exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨sub,⟨0⟩⟩,inferInstance,fun h => ((by decide : (1:ℕ) ≠ 2) h).elim⟩
  obtain ⟨iso,_⟩ := abelianization_from_circle (j ρ U) (rational_dense _ _) two vanish
  let t := e.trans iso
  rw [two]
  exact ⟨(Nat.card_congr t.toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card 2)),
    Finite.of_injective t t.injective,fun _ => ⟨t⟩⟩

include dense in
theorem trivial_abelian (prime : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters E C (ZMod ℓ))
    (triv : Subsingleton (MeasurableMeta ρ)) :
    Subsingleton (Ab (congruence ρ U cp).ker) := by
  have := compact_kernel ρ U cp
  have := open_basis C
  have kill := ab_zero («C» := C) («E» := E) (j ρ U) (rational_dense ρ (cosetAction ρ U)) prime
    (zero_invariant ρ U cp dense triv)
  let e := abEquiv (kernelEquiv ρ U cp)
  exact ⟨fun a b => e.injective ((kill (e a)).trans (kill (e b)).symm)⟩

include dense in
theorem abelian_card_of_vanishing
    (vanish : ∀ ℓ : ℕ, ℓ.Prime →
      ∃ (k : Type) (_ : Field k) (_ : CharP k ℓ), ∀ x : X E C k, x = 0)
    (size : Nat.card (MeasurableMeta ρ) ∣ 2) :
    Nat.card (Ab (congruence ρ U cp).ker) = Nat.card (MeasurableMeta ρ) := by
  rcases (Nat.dvd_prime Nat.prime_two).mp size with one|two
  · have prime : ∀ ℓ : ℕ, ℓ.Prime → InvariantCharacters E C (ZMod ℓ) := by
      intro ℓ hp
      obtain ⟨k,_,_,z⟩ := vanish ℓ hp
      exact prime_of_vanishing ℓ z
    have := trivial_abelian ρ U cp dense prime (Nat.card_eq_one_iff_unique.mp one).1
    apply Eq.trans _ one.symm
    exact Nat.card_eq_one_iff_unique.mpr ⟨this,⟨0⟩⟩
  obtain ⟨κ,ct,sur,_,_,_,iso⟩ := invariant_characters ρ U cp dense two
  obtain ⟨e,_⟩ := iso vanish
  exact (Nat.card_congr e.toEquiv).trans ((Nat.card_eq_fintype_card.trans (ZMod.card 2)).trans two.symm)

end
end ACSP.Arithmetic
