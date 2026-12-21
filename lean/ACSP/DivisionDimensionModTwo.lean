import ACSP.EvenDivisionUnits
import ACSP.FiniteAutomorphic
import ACSP.PrincipalEigenlines

/-! # The dimension criterion at an odd division prime in characteristic two -/
namespace ACSP.OddDivision
open NumberField IsDedekindDomain HeightOneSpectrum Hermitian Hermitian.QuaternionModel
open ClassSet Module Weil Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {D : Type} [NormedDivisionRing D] [IsUltrametricDist D] [ProperSpace D]
    {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    [StarRing D] [Algebra (v.adicCompletion F) D] (B : QuaternionModel (v.adicCompletion F) D)
    (norm : ∀ x, ‖x‖ = B.absolute x)
    {E k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    {π : Dˣ →* E ≃ₗ[k] E}

include norm in
theorem dimension_iff_mod_two (sm : Smooth π)
    (irr : ∀ W, Stable π W → W ≠ ⊥ → W = ⊤)
    {p : ℕ} (odd : Odd p) (small : ‖(p:D)‖ < 1) :
    finrank k E ≤ 2 ↔ ∀ d ∈ principalUnits D, B.normUnits d = 1 → π d = 1 := by
  constructor
  · intro dim d hd one
    exact principal_trivial_mod_two B π (smooth_open_kernel sm) dim odd small hd one
  intro kill
  have st : Stable π ⊤ := fun _ _ _ => Submodule.mem_top
  have bound := principal_bound B norm B.normUnits st (fun W _ => irr W)
    (fun y _ d hd nd => by rw [kill d hd nd]; rfl)
  simpa using bound

end
end ACSP.OddDivision
