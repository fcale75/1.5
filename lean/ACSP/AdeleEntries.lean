import ACSP.PlaneEntries
import ACSP.AdeleBlocks

/-!
# Quaternionic entries as finite adeles

The integral condition on the local factors is exactly the one
used in the restricted product. On rational points the coordinates
are the finite diagonal of the four quaternion coefficients.
-/
namespace ACSP.Arithmetic.AmbientPlane.LocalActions
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {Y : AmbientPlane B d M} (Q : Y.LocalActions)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

abbrev Index := Fin 3 × Fin 3 × Fin 4

def coefficients (B : QuaternionModel F D) (d : Fin 3 → Fˣ)
    (g : (B.hermitian d).group) (i : Index) : F :=
  B.vector.symm (g.val (Pi.basisFun D (Fin 3) i.1) i.2.1) i.2.2

theorem entries_diagonal (v : Pl) (g : (B.hermitian d).group) (b : Bool) (i : Index) :
    Q.entries v (Y.loc v g) (b,i) =
      algebraMap F (v.adicCompletion F) (coefficients B d (oriented g b) i) := by
  have e : oriented (Y.loc v g) b = Y.loc v (oriented g b) := by
    cases b
    · rfl
    exact (map_inv _ _).symm
  change IntegralCoefficients.homeo B v
    (Q.rows v (oriented (Y.loc v g) b) i.1 i.2.1) i.2.2 = _
  rw [e,rows,Q.diagonal,← basis_map (B.toLocal (algebraMap F (v.adicCompletion F))) i.1,
    localGroup,extendGroup_point]
  obtain ⟨j,k,l⟩ := i
  fin_cases l <;> rfl

variable (std : Q.standard)

def adelicEntries (std : Q.standard) : M.H → Entry → 𝔸ᶠ[F] :=
  M.coordinates (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F) Q.entries (O := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    (Q.standard_entries std)

theorem adelicEntries_closed : IsClosedEmbedding (Q.adelicEntries std) :=
  M.coordinates_closed (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (O := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) Q.entries (Q.standard_entries std) Q.entries_closed
    (fun _ => Valued.isOpen_valuationSubring _)

theorem adelicEntries_diagonal (g : (B.hermitian d).group) (b : Bool) (i : Index) :
    Q.adelicEntries std (Y.diagonal g) (b,i) =
      algebraMap F 𝔸ᶠ[F] (coefficients B d (oriented g b) i) := by
  apply FiniteAdeleRing.ext
  exact fun v => Q.entries_diagonal v g b i

end
end ACSP.Arithmetic.AmbientPlane.LocalActions
