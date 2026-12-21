import ACSP.BinaryFromSplit
import ACSP.DegreeOneExistence
import ACSP.RootSign

/-! # Changing the quadratic sign at the omitted place -/
namespace ACSP.FiniteIdeles
noncomputable section

open NumberField IsDedekindDomain Filter Topology TwoLines
open Arithmetic.FiniteIsometries.AtOdd
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "P" => arithmeticPrimes F
variable {a : Fˣ} {ε : Quadratic (Galois F)} {q : HeightOneSpectrum (𝓞 F)}

theorem quadratic_places (cft : ClassFieldTheory (P)) :
    GaloisInput ((P).reciprocity cft) :=
  ⟨(P).local_data (Progression.primes_arithmetic prime_progressions) cft,degree_one_dense F⟩

theorem local_change (cft : ClassFieldTheory (P)) (root : RootCharacter ε a)
    (lc : IsLocallyConstant ε) (ns : ¬IsSquare (algebraMap F (q.adicCompletion F) a.val)) :
    ε ((P).frob q) ≠ 1 ∨ ∃ g ∈ (P).inertiaGroup q, ε g ≠ 1 := by
  by_contra! h
  apply ns
  apply (root.split_iff ((P).completion q)).mp
  have sub : ((P).decomposition q).range ≤ ε.ker := by
    apply le_trans ((quadratic_places cft).generate q)
    apply Subgroup.topologicalClosure_minimal _ _ (lc.isClosed_fiber 1)
    apply (Subgroup.closure_le _).mpr
    rintro g (rfl|hg)
    · exact h.1
    exact h.2 _ hg
  exact fun g => sub (show _ ∈ ((P).decomposition q).range from ⟨g,rfl⟩)

theorem split_almost (cft : ClassFieldTheory (P)) (root : RootCharacter ε a)
    (lc : IsLocallyConstant ε) :
    ∀ᶠ v : Pl in cofinite, ε ((P).frob v) = 1 →
      IsSquare (algebraMap F (v.adicCompletion F) a.val) := by
  filter_upwards [action_almost _ (quadratic_places cft) a] with v h
  obtain ⟨D⟩ := h
  exact fun e => (root.split_iff ((P).completion v)).mp (D.split root lc e)

end
end ACSP.FiniteIdeles

