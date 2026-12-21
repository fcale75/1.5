import ACSP.PrimeAuxiliary

/-! # The cyclotomic action over an embedded subfield -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain IntermediateField Hermitian Auxiliary
open RationalPlace
noncomputable section
namespace Progression
variable {F : Type} [Field F] [NumberField F]
local notation "Ω" => AlgebraicClosure F
local notation "Pl" => HeightOneSpectrum (𝓞 F)

/-- Extend a chosen local embedding to the algebraic closure. -/
theorem extend {K L M : Type} [Field K] [Field L] [Field M] [IsAlgClosed M]
    [Algebra K L] [Algebra.IsAlgebraic K L] (e : K →+* M) :
    ∃ j : L →+* M, ∀ x : K, j (algebraMap K L x) = e x := by
  let : Algebra K M := e.toAlgebra
  let f : L →ₐ[K] M := IsAlgClosed.lift
  exact ⟨f.toRingHom,f.commutes⟩

omit [NumberField F] in
theorem conjugate {M : Type} [Field M] (e j : Ω →+* M)
    (same : ∀ x : F, j (algebraMap F Ω x) = e (algebraMap F Ω x)) :
    ∃ g : Galois F, ∀ x, e (g x) = j x := by
  let : Algebra Ω M := e.toAlgebra
  let : Algebra F M := (e.comp (algebraMap F Ω)).toAlgebra
  have : IsScalarTower F Ω M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : Ω →ₐ[F] M := ⟨j,same⟩
  exact ⟨f.restrictNormal' Ω,fun x => f.restrictNormal_commutes Ω x⟩

variable {p : ℕ} [Fact p.Prime]

omit [NumberField F] in
/-- If E embeds in the p-adics then the Galois group fixing E realizes
every automorphism of the p-th roots. -/
theorem on_fixing (E : IntermediateField F Ω) (ι : E →+* ℚ_[p])
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ p) (a : (ZMod p)ˣ) :
    ∃ g ∈ E.fixingSubgroup, hζ.autToPow F g = a := by
  let K := AlgebraicClosure ℚ_[p]
  let u := algebraMap ℚ_[p] K
  obtain ⟨j,hj⟩ := extend (L := Ω) (u.comp ι)
  have root := hζ.map_of_injective j.injective
  have t : IsPrimitiveRoot (j ζ) (p^(0+1)) := by simpa using root
  obtain ⟨τ,_,act⟩ := LocalInertia.cyclotomic_transitive Padic.norm_p_lt_one
    (fun _ h => LocalInertia.small_value h) t
    (t.pow_of_coprime a.val.val (by simpa using ZMod.val_coe_unit_coprime a))
  let k := τ.toRingEquiv.toRingHom.comp j
  have same (x : E) : k x = j x := by
    change τ (j (algebraMap E Ω x)) = j (algebraMap E Ω x)
    rw [hj]
    exact τ.commutes (ι x)
  obtain ⟨g,hg⟩ := conjugate (F := F) j k (fun x => same (algebraMap F E x))
  refine ⟨g,(mem_fixingSubgroup_iff E g).mpr ?_,Units.ext (ZMod.val_injective _ ?_)⟩
  · intro x hx
    exact j.injective ((hg x).trans (same ⟨x,hx⟩))
  · apply root.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [← map_pow,hζ.autToPow_spec F g,hg]
    exact act

end Progression
end
end ACSP.FiniteIdeles
