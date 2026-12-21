import ACSP.AlbertPrimes

/-! # Splitting the planes of the norm at the first of the two auxiliary places -/
namespace ACSP.Cayley.Double
open NumberField IsDedekindDomain IntermediateField Auxiliary Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F : Type} [Field F] [NumberField F] (d : Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)


theorem square_primes {I : Type} [Finite I] (a : I → F) :
    ∃ w z : Pl, w ≠ z ∧ (2 : 𝓞 F) ∉ w.asIdeal ∧
      (∀ i, ∃ y : w.adicCompletion F, y^2 = algebraMap F (w.adicCompletion F) (a i)) ∧
      ∃ r : z.adicCompletion F, r^2 = -algebraMap F (z.adicCompletion F) d.val := by
  choose b hb using (fun i => IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgebraicClosure F) (a i)) (by decide : 0 < 2))
  let L := IntermediateField.adjoin F (Set.range b)
  let : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  let : NumberField L := NumberField.of_module_finite F L
  let y (i : I) : L := ⟨b i,IntermediateField.subset_adjoin F _ ⟨i,rfl⟩⟩
  have eq (i : I) : y i ^ 2 = algebraMap F L (a i) := Subtype.ext (hb i)
  obtain ⟨p,hp,big,⟨τ⟩⟩ := large_embedding L 2
  let σ := τ.toRingHom.comp (algebraMap F L)
  obtain ⟨e,_,_,base⟩ := PrimeTopology.padic σ
  obtain ⟨q,hq,gt,η,x,hx⟩ := rotation_prime d p
  obtain ⟨f,_,_,hz⟩ := PrimeTopology.padic η
  refine ⟨_,_,EmbeddingPrime.disjoint σ η gt.ne,?_,fun i => ⟨e.symm (τ (y i)),?_⟩,
    f.symm x,?_⟩
  · intro mem
    have dvd := (EmbeddingPrime.nat_mem σ 2).mp (by rw [Nat.cast_ofNat]; exact mem)
    exact (not_le_of_gt big) (Nat.le_of_dvd (by decide) dvd)
  · apply e.injective
    rw [map_pow,RingEquiv.apply_symm_apply,← map_pow,eq,base]
    rfl
  apply f.injective
  rw [map_pow,RingEquiv.apply_symm_apply,map_neg,hz,hx]

end
end ACSP.Cayley.Double
