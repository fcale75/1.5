import ACSP.LocalNeighborSum

/-! # Reading the roots on a single spherical vector

A nonzero upper triangular functional separates the spherical line,
so evaluation computes the entire neighbor sum. -/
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

variable (T : BorelTest M.chart.toMonoidHom τ)
    (ir : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤)

include ir in
theorem Standard.detect_fixed {x : Y} (hx : x ∈ fixedSpace τ (L.K v).toSubgroup)
    (zero : T.f x = 0) : x = 0 := by
  apply detects T.nz ir
  intro h
  obtain ⟨m,rfl⟩ := M.chart.surjective h
  obtain ⟨g,c,e,hc,z,d₀,d₁⟩ := upper_decomposition (Oᵥ).mem_or_inv_mem m
  rw [e,map_mul,map_mul,LinearEquiv.mul_apply,hx _ ((M.integral c).mpr hc)]
  exact (T.upper g (Units.mk0 _ d₀) (Units.mk0 _ d₁) z rfl rfl x).trans
    (by rw [zero,mul_zero])

include hπ hb ir in
theorem Standard.local_trace [Fintype (κ)] {x : Y} (hx : x ∈ fixedSpace τ (L.K v).toSubgroup) :
    ∑ z : Option (κ), τ (M.neighbor π b z) x =
      ((v.asIdeal.absNorm : ℂ) * (T.α π).val + (T.β π).val) • x := by
  apply sub_eq_zero.mp
  apply M.detect_fixed T ir ((fixedSpace τ (L.K v).toSubgroup).sub_mem
    (M.fixed_neighbors π hπ b hb hx) ((fixedSpace τ (L.K v).toSubgroup).smul_mem _ hx))
  have hw : τ (M.chart.toMonoidHom (interchange (K))) x = x :=
    hx _ ((M.integral _).mpr (integral_interchange (Oᵥ).toSubring))
  rw [map_sub,map_smul,smul_eq_mul,← LocalHamilton.residue_card,sub_eq_zero]
  exact evaluate_lines M.chart.toMonoidHom T (O := (Oᵥ).toSubring) b π hw

include ir in
theorem Standard.local_unramified {x : Y} (nx : x ≠ 0)
    (hx : x ∈ fixedSpace τ (L.K v).toSubgroup)
    (u : (K)ˣ) (hu : Valued.v u.val = 1) : T.α u = 1 ∧ T.β u = 1 := by
  have split (h : L.G v) : ∃ g, ∃ a : L.G v, h = M.chart.toMonoidHom g * a ∧
      ∀ c, Commute a (M.chart.toMonoidHom c) := by
    obtain ⟨g,rfl⟩ := M.chart.surjective h
    exact ⟨g,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
  have inv : Valued.v (u⁻¹).val ≤ 1 := by
    rw [Units.val_inv_eq_inv_val,map_inv₀,hu,inv_one]
  exact T.unramified ir (Oᵥ).mem_or_inv_mem split nx
    (fun c hc => hx _ ((M.integral c).mpr hc)) u hu.le inv

end
end ACSP.LocalGroups
