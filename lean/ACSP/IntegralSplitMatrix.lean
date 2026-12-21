import ACSP.EmbeddingPrime

/-! # Integral interpolation at the places of a completely split prime

Lift each coordinate vector in the product of residue fields. The
matrix of the lifts reduces to the identity, so it is invertible
over the local integer ring.
-/
namespace ACSP.Auxiliary.SplitAt
open NumberField IsDedekindDomain Matrix EmbeddingPrime
open scoped TensorProduct Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "T" => E →ₐ[ℚ] ℚ_[p]
local notation "O" => ℤ_[p]
local notation "A" => ℤ_[p] ⊗[ℤ] (𝓞 E)

theorem separate_integer (s : SplitAt E p) (j : T) :
    ∃ a : 𝓞 E, ∀ i : T, PadicInt.toZMod (integers i.toRingHom a) =
      if i = j then 1 else 0 := by
  let P := fun i : T => (EmbeddingPrime.place i.toRingHom).asIdeal
  have co : Pairwise (Function.onFun IsCoprime P) := by
    intro i l ne
    exact Ideal.isCoprime_of_isMaximal (I := (EmbeddingPrime.place i.toRingHom).asIdeal)
      (J := (EmbeddingPrime.place l.toRingHom).asIdeal) (fun e =>
        ne (EmbeddingPrime.injective s (HeightOneSpectrum.ext e)))
  obtain ⟨a,h⟩ := Ideal.exists_forall_sub_mem_ideal co (fun i => if i = j then 1 else 0)
  refine ⟨a,fun i => ?_⟩
  have e : integers i.toRingHom (a - if i = j then 1 else 0) ∈
      IsLocalRing.maximalIdeal ℤ_[p] := h i
  rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_sub,sub_eq_zero] at e
  rw [e]
  split <;> simp

def integralMatrix (a : (T) → 𝓞 E) : Matrix (T) (T) (O) :=
  .of fun i j => integers i.toRingHom (a j)

theorem unit_matrix (s : SplitAt E p) : ∃ a : (T) → 𝓞 E, IsUnit (integralMatrix a) := by
  choose a h using separate_integer s
  have eq : PadicInt.toZMod.mapMatrix (integralMatrix a) = 1 :=
    Matrix.ext fun i j => (h j i).trans Matrix.one_apply.symm
  refine ⟨a,(Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal,← PadicInt.ker_toZMod,RingHom.mem_ker,
    RingHom.map_det,eq,det_one]
  exact one_ne_zero

theorem integral_interpolation (s : SplitAt E p) (x : (T) → O) :
    ∃ (a : (T) → 𝓞 E) (c : (T) → O), ∀ i : T,
      ∑ j, c j * integers i.toRingHom (a j) = x i := by
  obtain ⟨a,ha⟩ := unit_matrix s
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ha x
  refine ⟨a,c,fun i => ?_⟩
  rw [← hc,mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end
end ACSP.Auxiliary.SplitAt
