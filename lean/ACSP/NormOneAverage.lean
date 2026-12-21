import ACSP.AverageZeta

/-! # Averaging in the norm kernel

A norm twist is invisible at all centers of the balls in the test.
-/
namespace ACSP.ClassSet
open Weil
noncomputable section
variable {D V k : Type} [NormedDivisionRing D] [IsUltrametricDist D]
    [Field k] [AddCommGroup V] [Module k V] (π : Dˣ →* V ≃ₗ[k] V)

variable {N : Type} [CommGroup N] (ν : Dˣ →* N)

def NormOneAverage {n : ℕ} (d : Fin n → Dˣ) : Prop :=
  0 < n ∧ (∀ i, d i ∈ principalUnits D ∧ ν (d i) = 1) ∧
    ∀ v g, g ∈ principalUnits D → ν g = 1 →
      π g (∑ i, π (d i) v) = ∑ i, π (d i) v

theorem exists_norm_one_average [Finite π.range] :
    ∃ (n : ℕ) (d : Fin n → Dˣ), NormOneAverage π ν d := by
  let H := principalSubgroup D ⊓ ν.ker
  let G := H.map π
  have : Finite G := Finite.of_injective (Subgroup.inclusion
    (show G ≤ π.range from Subgroup.map_le_range π H)) (Subgroup.inclusion_injective _)
  let _ := Fintype.ofFinite G
  let e := (Fintype.equivFin G).symm
  choose a ha he using fun g : G => g.property
  refine ⟨Fintype.card G,fun i => a (e i),Fintype.card_pos,fun i => ha (e i),?_⟩
  intro v g hg ng
  have eq : ∑ i, π (a (e i)) v = ∑ z : G, z.val v := by
    simp only [he]
    exact Equiv.sum_comp e (fun z => z.val v)
  rw [eq,map_sum]
  let u : G := ⟨π g,⟨g,⟨hg,ng⟩,rfl⟩⟩
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun z : G => z.val v)

variable {π ν} {W : Submodule k V} {n : ℕ} {d : Fin n → Dˣ}

theorem NormOneAverage.fixed (avg : NormOneAverage π ν d) [CharZero k]
    (st : Stable π W) (irr : ∀ Z ≤ W, Stable π Z → Z ≠ ⊥ → Z = W)
    {v : V} (hv : v ∈ W) (L : V →ₗ[k] k) (ne : L v ≠ 0)
    (test : ∑ i, L (π (d i) v) = (n:k) * L v) :
    ∀ y ∈ W, ∀ g ∈ principalUnits D, ν g = 1 → π g y = y := by
  let w := ∑ i, π (d i) v
  have hw : w ∈ W := W.sum_mem fun i _ => st (d i) _ hv
  have nw : w ≠ 0 := by
    intro zero
    rw [← map_sum,show ∑ i, π (d i) v = 0 from zero,map_zero] at test
    exact mul_ne_zero (Nat.cast_ne_zero.mpr avg.1.ne') ne test.symm
  exact fixed_norm_kernel (H := principalSubgroup D) (ν := ν) st irr
    (fun g _ hu => principal_conjugate g hu) hw nw (avg.2.2 v)

end
end ACSP.ClassSet

namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel ClassSet
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] [StarRing D] [Algebra (v.adicCompletion F) D]
    [IsUltrametricDist D] (C : QuaternionModel (v.adicCompletion F) D)
    {k N : Type} [Field k] [CommGroup N] {ν : Dˣ →* N}

theorem ZetaEquation.norm_one (norm : ∀ x, ‖x‖ = C.absolute x)
    {m : ℕ} (dim : m ≤ 2) {b : Dˣ → k} {χ : N →* kˣ}
    (h : ZetaEquation C m 0 (fun u => (χ (ν u)).val * b u))
    {n : ℕ} {d : Fin n → Dˣ} (units : ∀ i, d i ∈ principalUnits D ∧ ν (d i) = 1) :
    AverageEquation C d b := by
  have e := h.average C norm dim (fun i => (units i).1)
  have one (i) : ν (d i) = 1 := (units i).2
  unfold AverageEquation at e ⊢
  simpa only [one,map_one,Units.val_one,one_mul] using e

end
end ACSP.OddDivision
