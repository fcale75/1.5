import ACSP.IntegralBlockBounds

/-! # The full integral group has relatively compact image at the finite places -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix Shear NumberField Topology Arithmetic.LocalIsometry Auxiliary
open scoped NumberField.AdeleRing Matrix
noncomputable section
attribute [local instance] hausdorff disconnected_space
variable {F I : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable (t : ℕ) (H : Mat (QuadraticAlgebra F a 0))

theorem away_bound :
    ∃ S : Set (awayGroup t H), IsCompact S ∧
      ∀ x ∈ integralSpecial H, diagonalAway t H x ∈ S := by
  obtain ⟨V,cp,h⟩ := block_bound t H
  have c := (full t H).cl.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_singleton (x := (1 : 𝔸ᶠ[ℚ]ˣ))).prod cp)
  refine ⟨_,(awayEquiv t H).toHomeomorph.isCompact_preimage.mpr c,?_⟩
  intro x hx
  have e : (awayEquiv t H).toHomeomorph (diagonalAway t H x) = (full t H).diag x :=
    away_diagonal t H x
  rw [Set.mem_preimage,e]
  refine ⟨?_,h x hx⟩
  change scalar ℚ t x.val.1 = 1
  rw [show x.val.1 = 1 from hx.1.1,map_one]

variable [Fact t.Prime] (τ : I → QuadraticAlgebra F a 0 →+* ℚ_[t])

theorem split_bound :
    ∃ S : Set (GroupAt ℚ_[t] I), IsCompact S ∧
      ∀ x ∈ integralSpecial H, atSplit τ (fun _ => 1) x.val ∈ S := by
  let O := PadicInt.subring t
  have cp : IsCompact (O : Set ℚ_[t]) := isCompact_iff_compactSpace.mpr (PadicInt.compactSpace t)
  have m : IsCompact (O.matrix (n := Fin 3) : Set (Mat ℚ_[t])) :=
    vectors_compact _ (vectors_compact _ cp)
  obtain ⟨V,c,b⟩ := unit_bound _ m
  have mem (x : GU H) (hx : x ∈ integralSpecial H) (i : I) :
      (GeneralLinearGroup.map (τ i) x.val.2).val ∈ O.matrix :=
    fun j l => EmbeddingPrime.integral (τ i) ⟨x.val.2.val j l,hx.2.1 j l⟩
  refine ⟨_,(isCompact_singleton (x := (1 : ℚ_[t]ˣ))).prod
    (isCompact_univ_pi fun _ : I => c),?_⟩
  intro x hx
  refine ⟨?_,fun i _ => ?_⟩
  · change Units.map (algebraMap ℚ ℚ_[t]).toMonoidHom x.val.1 = 1
    rw [show x.val.1 = 1 from hx.1.1,map_one]
  change MulAut.conj (1 : GL (Fin 3) ℚ_[t]) (GeneralLinearGroup.map (τ i) x.val.2) ∈ V
  rw [map_one,MulAut.one_apply]
  apply b _ (mem x hx i)
  rw [← map_inv]
  exact mem x⁻¹ ((integralSpecial H).inv_mem hx) i

end
end ACSP.Picard.Sim.Away.Quadratic
