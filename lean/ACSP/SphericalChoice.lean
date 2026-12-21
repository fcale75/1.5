import ACSP.LocalSphericalRoots
import ACSP.SatakeInChart

/-! # Independence of the two spherical coefficients

The neighbor sum and the central scalar determine the sum and product
of the arithmetic roots in any integral matrix realization. -/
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


variable (M' : Standard L v (Z.norms.n v)) (T : BorelTest M.chart.toMonoidHom τ)
    (T' : BorelTest M'.chart.toMonoidHom τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)

include hπ ir in
theorem Standard.same_trace (odd : AwayFromTwo v) {x : Y} (nx : x ≠ 0)
    (hx : x ∈ fixedSpace τ (L.K v).toSubgroup) :
    (v.asIdeal.absNorm : ℂ) * (T.α π).val + (T.β π).val =
      (v.asIdeal.absNorm : ℂ) * (T'.α π).val + (T'.β π).val := by
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (κ)
  choose b hb using fun u : (κ) => residue_surjective u
  let f : L.H → ℂ := fun a => T.f (τ ((L.factor v).proj a) x)
  have fix : sphericalFunction L v f := by
    intro g hg a
    dsimp only [f]
    rw [map_mul,(L.factor v).left,map_mul,LinearEquiv.mul_apply,hx g hg]
  have eq := M.same_values M' π hπ b hb odd f fix 1
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype] at eq
  simp only [f,one_mul,(L.factor v).left] at eq
  rw [← map_sum,← map_sum,M.local_trace π hπ b hb T ir hx,
    M'.local_trace π hπ b hb T' ir hx,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  exact mul_right_cancel₀ (fun z => nx (M.detect_fixed T ir hx z)) eq

variable (J : LocalAlgebras B Z)

include J hπ ir in
theorem Standard.same_polynomial (odd : AwayFromTwo v) {x : Y} (nx : x ≠ 0)
    (hx : x ∈ fixedSpace τ (L.K v).toSubgroup)
    (a : (K)ˣ) (ha : Valued.v a.val = exp (-1 : ℤ)) :
    (Polynomial.X - Polynomial.C ((v.asIdeal.absNorm : ℂ)*(T.α π).val)) *
      (Polynomial.X - Polynomial.C (T.β π).val) =
    (Polynomial.X - Polynomial.C ((v.asIdeal.absNorm : ℂ)*(T'.α a).val)) *
      (Polynomial.X - Polynomial.C (T'.β a).val) := by
  have tr := M.same_trace π hπ M' T T' ir odd nx hx
  have scalar (S : Standard L v (Z.norms.n v)) (C : BorelTest S.chart.toMonoidHom τ) :
      τ (J.scalar v π) x = ((C.α π).val * (C.β π).val) • x := by
    rw [← J.standard_scalar S]
    refine scalar_formula S.chart.toMonoidHom C ir π ?_ x
    intro y
    obtain ⟨w,rfl⟩ := S.chart.surjective y
    exact (central_scalar π w).map S.chart
  have prod := smul_left_injective ℂ nx ((scalar M T).symm.trans (scalar M' T'))
  have val : Valued.v (a*π⁻¹).val = 1 := by
    rw [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀,ha,hπ,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  obtain ⟨α,β⟩ := M'.local_unramified T' ir nx hx _ val
  rw [map_mul,map_inv,mul_inv_eq_one] at α β
  have form (a b : ℂ) :
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
        Polynomial.X^2 - Polynomial.C (a+b)*Polynomial.X + Polynomial.C (a*b) := by
    rw [map_add,map_mul]
    ring
  rw [α,β,form,form,tr,mul_assoc _ (T.α π).val (T.β π).val,
    mul_assoc _ (T'.α π).val (T'.β π).val,prod]

end
end ACSP.LocalGroups
