import ACSP.ComplexHeckeChoice
import ACSP.ComplexSplitEuler

/-! # The neighbor sum on a local spherical vector

Left multiplication by an integral element permutes the right cosets.
The sum is fixed even before applying a functional. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero



open Arithmetic WithZero ClassSet.Neighbor SplitCoordinates IsLocalRing
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "κ" => ResidueField (v.adicCompletionIntegers F)
local notation "G₂" => GL (Fin 2) (K)
local notation "Δ" => GeneralLinearGroup.det

variable {Z : LocalNorms (F := F) L}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {τ : L.G v →* Y ≃ₗ[ℂ] Y}
    (M : Standard L v (Z.norms.n v))
    (π : (v.adicCompletion F)ˣ) (hπ : Valued.v π.val = exp (-1 : ℤ))
    (b : ResidueField (v.adicCompletionIntegers F) → v.adicCompletionIntegers F)
    (hb : ∀ u, residue (v.adicCompletionIntegers F) (b u) = u)

include hπ hb in
theorem Standard.translate_neighbor (g : L.G v) (hg : g ∈ L.K v) (z : Option (κ)) :
    ∃! u, (M.neighbor π b u)⁻¹ * (g * M.neighbor π b z) ∈ L.K v := by
  let t := rep (O := (Oᵥ).toSubring) b z
  have ht : M.chart t ∈ L.K v := (M.integral _).mpr (Neighbor.integral b z)
  have eq : g * M.neighbor π b z = (g * M.chart t) * M.chart (dilation π) := by
    rw [Standard.neighbor,map_mul,← mul_assoc]
  rw [eq]
  exact M.unique_neighbor π hπ b hb _ ((L.K v).mul_mem hg ht)

include hπ hb in
theorem Standard.fixed_neighbors [Fintype (κ)] {x : Y}
    (hx : x ∈ fixedSpace τ (L.K v).toSubgroup) :
    (∑ z : Option (κ), τ (M.neighbor π b z) x) ∈ fixedSpace τ (L.K v).toSubgroup := by
  intro g hg
  choose u hu using fun z => (M.translate_neighbor π hπ b hb g hg z).exists
  have back (z : Option (κ)) :
      (M.neighbor π b z)⁻¹ * (g⁻¹ * M.neighbor π b (u z)) ∈ L.K v := by
    have inv := (L.K v).inv_mem (hu z)
    simp only [_root_.mul_inv_rev,inv_inv,mul_assoc] at inv
    exact inv
  have inj : Function.Injective u := by
    intro z w eq
    apply (M.translate_neighbor π hπ b hb g⁻¹ ((L.K v).inv_mem hg) (u z)).unique (back z)
    rw [eq]
    exact back w
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.ofBijective u (Finite.injective_iff_bijective.mp inj))
  intro z
  rw [← LinearEquiv.mul_apply,← map_mul]
  exact (on_cosets hx (hu z)).symm

end
end ACSP.LocalGroups
