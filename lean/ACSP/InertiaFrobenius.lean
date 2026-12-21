import ACSP.InertiaReduction
import ACSP.InertiaDescent

/-! # The fixed residues of arithmetic Frobenius -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles
namespace AtOdd
open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
variable (C : FiniteIdeles.Reciprocity F)


open Polynomial in
theorem fixed_residue {k L : Type} [Field k] [Finite k] [Field L]
    (j : k →+* L) {x : L} (hx : x ^ Nat.card k = x) : ∃ z, j z = x := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hx
  have h : 1 < Fintype.card k := Fintype.one_lt_card
  let P : Polynomial k := Polynomial.X ^ Fintype.card k - Polynomial.X
  have card : P.roots.card = P.natDegree := by
    unfold P
    rw [FiniteField.roots_X_pow_card_sub_X,FiniteField.X_pow_card_sub_X_natDegree_eq k h]
    simp
  have mem : x ∈ Multiset.map j P.roots := by
    rw [roots_map_of_injective_of_card_eq_natDegree j.injective card]
    unfold P
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
      mem_roots (FiniteField.X_pow_card_sub_X_ne_zero L h)]
    simp [Polynomial.IsRoot,hx]
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp mem
  exact ⟨z,hz⟩

theorem fixed_lift {x : Ω} (hx : ‖x‖ ≤ 1) (eq : ‖x ^ v.asIdeal.absNorm - x‖ < 1) :
    ∃ b : Kᵥ, ‖x - algebraMap Kᵥ Ω b‖ < 1 := by
  let m := smallIdeal Ω
  have : m.IsMaximal := maximal_small _
  let := Ideal.Quotient.field m
  let := Ideal.Quotient.field v.asIdeal
  let u : 𝓞 F →+* Kᵥ := (algebraMap F Kᵥ).comp (algebraMap (𝓞 F) F)
  let f := (algebraMap Kᵥ Ω).comp u
  have bound (a : 𝓞 F) : f a ∈ order Ω := by
    change ‖algebraMap Kᵥ Ω (u a)‖ ≤ 1
    rw [LocalInertia.norm_base,Valued.toNormedField.norm_le_one_iff]
    exact HeightOneSpectrum.coe_algebraMap_mem (𝓞 F) F v a
  let π := Ideal.Quotient.mk m
  let j := π.comp (f.codRestrict (order Ω) bound)
  have zero (a : 𝓞 F) (ha : a ∈ v.asIdeal) : j a = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ‖algebraMap Kᵥ Ω (u a)‖ < 1
    rw [LocalInertia.norm_base]
    exact (FinitePlace.norm_lt_one_iff_mem F v a).mpr ha
  let g := Ideal.Quotient.lift v.asIdeal j zero
  let t : order Ω := ⟨x,hx⟩
  have root : (π t) ^ Nat.card (𝓞 F ⧸ v.asIdeal) = π t := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.mpr eq
  obtain ⟨z,hz⟩ := fixed_residue g root
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨u a,Ideal.Quotient.eq.mp (show π t = j a from hz.symm)⟩

def usualFrobenius : Prop :=
  ∀ w : Pl, ∀ x : AlgebraicClosure (w.adicCompletion F), ‖x‖ ≤ 1 →
    ‖C.lift w x - x ^ w.asIdeal.absNorm‖ < 1

theorem usualFrobenius.base (h : usualFrobenius C) (x : Ω)
    (hx : ‖x‖ ≤ 1) (fixed : C.lift v x = x) :
    ∃ b : Kᵥ, ‖x - algebraMap Kᵥ Ω b‖ < 1 := by
  apply fixed_lift hx
  have near := h v x hx
  rwa [fixed,norm_sub_rev] at near

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

