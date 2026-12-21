import ACSP.CyclicSpectrum
import ACSP.IntegralModelReduction

/-! # Finding a good prime with nonzero trace modulo two

A nonscalar element of odd order on wild inertia has nonzero residual
trace. Match its conjugacy class in the residual representation. -/
namespace ACSP.FiniteIdeles
open Matrix NumberField IsDedekindDomain Filter Hecke OddDivision
noncomputable section
variable {F : Type} [Field F] [NumberField F] {R : Reciprocity F}
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} {k : Type} [Field k] [CharP k 2]
    (σ : order (PadicAlgCl 2) →+* k)
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)} (M : IntegralModel ρ)


theorem nonzero_good_trace
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal)
    (non : ¬ WildReciprocity.Scalar R v ρ)
    {S : Set (HeightOneSpectrum (𝓞 F))} (cof : S ∈ cofinite) :
    ∃ q ∈ S, σ (M.τ (R.frob q)).val.trace ≠ 0 := by
  by_contra! all
  apply non
  intro g
  have : CompactSpace (R.wild v) := isCompact_iff_compactSpace.mp (R.closed v).isCompact
  have op : Inertia.OddPowers (R.wild v) := by
    apply Inertia.odd_powers_of_index
    intro N
    obtain ⟨n,h⟩ := R.powers v p prime over N
    rw [h]
    exact odd.pow
  obtain ⟨m,hm,pow⟩ := op g _ (((R.smooth_at_odd prime odd over ρ ct).isOpen_fiber 1).mem_nhds
    (map_one _))
  have per : M.τ g.val ^ m = 1 := by
    rw [← map_pow,← MonoidHom.mem_ker,M.kernel]
    exact pow
  have z : σ (M.τ g.val).val.trace = 0 := by
    obtain ⟨x,e,⟨q,hq,hx⟩⟩ := mem_closure_iff.mp (R.toFrobeniusPlaces.dense cof g.val)
      _ ((M.modRep_lc σ).isOpen_fiber (M.modRep σ g.val)) rfl
    have he : M.modRep σ x = M.modRep σ g.val := e
    have tr (y : Galois F) :
        σ (M.τ y).val.trace = (M.modRep σ y).val.trace := by
      rw [AddMonoidHom.map_trace]
      rfl
    rw [tr,← he,TwoLines.trace_eq ((M.modRep σ).map_isConj hx.symm),← tr]
    exact all q hq
  obtain ⟨c,hc⟩ := Inertia.scalar_of_odd_order σ _ z ⟨m,hm,per⟩
  exact ⟨c.val,M.scalar_back _ hc⟩

end
end ACSP.FiniteIdeles
