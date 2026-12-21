import ACSP.ParityIntegral

/-!
# All vectors of the chosen space are spherical at almost every place

Take the intersection of the open right stabilizers of a basis.
The resulting neighborhood in the full adelic group will also be
used to choose the level away from the prescribed places.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ) (c : Integral B v)
    (odd : (2 : 𝓞 F) ∉ v.asIdeal)


variable {W : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}

theorem common_period (fd : FiniteDimensional (Coeff 2) W)
    (le : W ≤ Balls.functions (Coeff 2) J.points.normOne.range) :
    ∃ O : Set L.H, IsOpen O ∧ 1 ∈ O ∧
      ∀ g : P.norms.ν.ker, g.val ∈ O → ∀ w ∈ W, g ∈ periods w := by
  let b := finBasis (Coeff 2) W
  let C := norm_classes J J.compact_normOne
  let U : Set P.norms.ν.ker := ⋂ i, (periods (b i).val : Set P.norms.ν.ker)
  have op : IsOpen U := isOpen_iInter_of_finite fun i =>
    C.open_periods (le (b i).property).1 (le (b i).property).2
  obtain ⟨O,o,e⟩ := isOpen_induced_iff.mp op
  have iff (g : P.norms.ν.ker) : g.val ∈ O ↔ ∀ i, g ∈ periods (b i).val := by
    change g ∈ Subtype.val ⁻¹' O ↔ _
    rw [e]
    exact Set.mem_iInter
  refine ⟨O,o,(iff 1).mpr (fun _ => Subgroup.one_mem _),?_⟩
  intro g hg w hw
  have fix : Balls.post W g W.subtype = W.subtype := by
    apply b.ext
    intro i
    exact funext ((iff g).mp hg i)
  exact congrFun (DFunLike.congr_fun fix ⟨w,hw⟩)

theorem spherical (fd : FiniteDimensional (Coeff 2) W)
    (le : W ≤ Balls.functions (Coeff 2) J.points.normOne.range) :
    ∀ᶠ w : Pl in cofinite, ∀ b : Integral B w, ∀ h : (2 : 𝓞 F) ∉ w.asIdeal,
      (place J d b h).Spherical W.subtype := by
  obtain ⟨O,op,one,fix⟩ := common_period J fd le
  filter_upwards [standard_almost J d,L.contains_integral op one] with w std inc
  intro b h
  change ∀ g ∈ Line.integralMatrices (w.adicCompletionIntegers F).toSubring,
    Balls.post W (secondLine b d J g) W.subtype = W.subtype
  intro g hg
  have mem : (secondLine b d J g).val ∈ O := by
    rw [← second_SL]
    exact inc _ ((std b _).mpr (SL_integral _ hg))
  exact LinearMap.ext fun y => funext (fix _ mem _ y.property)

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

