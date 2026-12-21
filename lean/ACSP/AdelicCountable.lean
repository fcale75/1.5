import ACSP.AdelicCompact
import ACSP.FiniteIsometries

/-!
# Countable bases for the finite adelic isometry groups

On a compact subset, the coordinates give a topological embedding
in the ordinary countable product. Countably many translates of the
given compact open level cover the restricted product.
-/
namespace ACSP
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Topology TopologicalSpace
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)

theorem LocalGroups.second (L : LocalGroups Pl) (U : OpenSubgroup L.H)
    (cp : IsCompact (U : Set L.H)) (sc : ∀ v, SecondCountableTopology (L.G v)) :
    SecondCountableTopology L.H := by
  have : Countable Pl := by
    let A := fun n : ℕ => {v : Pl | v.asIdeal.absNorm ≤ n}
    have fin (n : ℕ) : (A n).Finite :=
      Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le n
    apply Set.countable_univ_iff.mp
    exact (Set.countable_iUnion fun n => (fin n).countable).mono fun v _ =>
      Set.mem_iUnion.mpr ⟨v.asIdeal.absNorm,Nat.le_refl _⟩
  let V := fun x : L.H => (x * ·) '' (U : Set L.H)
  have op (x : L.H) : IsOpen (V x) := isOpenMap_mul_left x _ U.isOpen
  have cover : Set.univ ⊆ ⋃ x, V x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x,1,U.one_mem,mul_one x⟩
  obtain ⟨S,c,h⟩ := isLindelof_univ.elim_countable_subcover V op cover
  have := c.to_subtype
  have second (s : S) : SecondCountableTopology (V s.val) := by
    have : CompactSpace (V s.val) :=
      isCompact_iff_compactSpace.mp (cp.image (continuous_const.mul continuous_id))
    have ct : Continuous (fun x : V s.val => (x.val : ∀ v, L.G v)) :=
      RestrictedProduct.continuous_coe.comp continuous_subtype_val
    exact (ct.isClosedEmbedding (fun _ _ e => Subtype.ext (DFunLike.coe_injective e))).isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := fun s : S => V s.val)
    (fun s => op s.val)
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp (h (Set.mem_univ x))
  obtain ⟨m,a⟩ := Set.mem_iUnion.mp hs
  exact Set.mem_iUnion.mpr ⟨⟨s,m⟩,a⟩

namespace Arithmetic.FiniteIsometries
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra F D] (B : QuaternionModel F D)
    {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ)

theorem second_at (v : Pl) : SecondCountableTopology (points B d v) := by
  have : SecondCountableTopology (B.completed v) := (IntegralCoefficients.homeo B v).secondCountableTopology
  exact (LocalIsometry.embedding (B.localModel (algebraMap F (v.adicCompletion F)))
    (localDiagonal d (algebraMap F (v.adicCompletion F)))).secondCountableTopology

theorem second (U : OpenSubgroup (groups B d).H) (cp : IsCompact (U : Set (groups B d).H)) :
    SecondCountableTopology (groups B d).H := (groups B d).second U cp (second_at B d)

end Arithmetic.FiniteIsometries
end
end ACSP
