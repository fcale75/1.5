import ACSP.ComplexHecke

/-! # Changing matrix coordinates in the classical Hecke sum -/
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



open WithZero ClassSet.Neighbor SplitCoordinates IsLocalRing
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "κ" => ResidueField (v.adicCompletionIntegers F)
local notation "G₂" => GL (Fin 2) (K)
local notation "Δ" => GeneralLinearGroup.det

theorem Standard.uniformizer_coset {n : L.G v →* (K)ˣ} (M T : Standard L v n)
    (odd : AwayFromTwo v) (π : (K)ˣ) (hπ : Valued.v π.val = exp (-1 : ℤ)) :
    ∃ k l : L.G v, k ∈ L.K v ∧ l ∈ L.K v ∧ M.chart (dilation π) = k * T.chart (dilation π) * l := by
  let e := M.chart.toMulEquiv.trans T.chart.toMulEquiv.symm
  have h (g : G₂) : T.chart (e g) = M.chart g := T.chart.apply_symm_apply _
  have d (g : G₂) : Δ (e g) = Δ g := by rw [← T.det,h,M.det]
  have int (g : G₂) : integralGL (Oᵥ).toSubring g → integralGL (Oᵥ).toSubring (e g) := by
    rw [← M.integral,← T.integral,h]
    exact id
  obtain ⟨k,l,hk,hl,dir⟩ := same_neighbor odd e d int π hπ
  refine ⟨T.chart k,T.chart l,(T.integral _).mpr hk,(T.integral _).mpr hl,?_⟩
  have eq := congrArg T.chart dir
  rw [h,map_mul,map_mul] at eq
  exact eq

variable {n : L.G v →* (v.adicCompletion F)ˣ} (M T : Standard L v n)
    (π : (v.adicCompletion F)ˣ) (hπ : Valued.v π.val = exp (-1 : ℤ))
    (b : (ResidueField (v.adicCompletionIntegers F)) → (v.adicCompletionIntegers F)) (hb : ∀ u, residue (v.adicCompletionIntegers F) (b u) = u)

def Standard.neighbor (z : Option (κ)) : L.G v :=
  M.chart (rep (O := (Oᵥ).toSubring) b z * dilation π)

include hπ hb in
theorem Standard.unique_neighbor (g : L.G v) (hg : g ∈ L.K v) :
    ∃! z, (M.neighbor π b z)⁻¹ * (g * M.chart (dilation π)) ∈ L.K v := by
  obtain ⟨w,rfl⟩ := M.chart.surjective g
  have int : π.val ∈ (Oᵥ).toSubring := by
    change Valued.v π.val ≤ 1
    rw [hπ,← exp_zero (M := ℤ),exp_le_exp]
    decide
  have eq (z : Option (κ)) : (M.neighbor π b z)⁻¹ *
      (M.chart w * M.chart (dilation π)) ∈ L.K v ↔
      integralGL (Oᵥ).toSubring ((dilation π)⁻¹ *
        ((rep (O := (Oᵥ).toSubring) b z)⁻¹*w) * dilation π) := by
    rw [← M.integral,Standard.neighbor]
    simp only [map_mul,map_inv,_root_.mul_inv_rev,mul_assoc]
  simp_rw [eq]
  exact Neighbor.unique (O := (Oᵥ).toSubring) (residue (Oᵥ)) int
    (Norms.uniformizer_residue v π hπ) b hb ((M.integral w).mp hg)

include hπ hb in
theorem Standard.match_neighbor (odd : AwayFromTwo v) (z : Option (κ)) :
    ∃! u, (T.neighbor π b u)⁻¹ * M.neighbor π b z ∈ L.K v := by
  obtain ⟨k,l,hk,hl,dir⟩ := M.uniformizer_coset T odd π hπ
  let g := M.chart (rep (O := (Oᵥ).toSubring) b z)
  have hg : g ∈ L.K v := (M.integral _).mpr (Neighbor.integral b z)
  have eq : M.neighbor π b z = (g*k * T.chart (dilation π)) * l := by
    rw [Standard.neighbor,map_mul,dir]
    simp only [g,mul_assoc]
  have rem (a : L.G v) : a*l ∈ L.K v ↔ a ∈ L.K v :=
    (L.K v).toSubgroup.mul_mem_cancel_right hl
  simp_rw [eq,← mul_assoc _ _ l,rem]
  exact T.unique_neighbor π hπ b hb _ ((L.K v).mul_mem hg hk)

include hπ hb in
theorem Standard.same_values (odd : AwayFromTwo v)
    (f : L.H → ℂ) (fix : sphericalFunction L v f) (y : L.H) :
    (∑ᶠ z : Option (κ), f (y * (L.factor v).incl (M.neighbor π b z))) =
      ∑ᶠ z : Option (κ), f (y * (L.factor v).incl (T.neighbor π b z)) := by
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite (κ)
  choose u hu using fun z => (M.match_neighbor T π hπ b hb odd z).exists
  have symm {x y : L.G v} (h : x⁻¹*y ∈ L.K v) : y⁻¹*x ∈ L.K v := by
    simpa using (L.K v).inv_mem h
  have inj : Function.Injective u := by
    intro z w eq
    apply (T.match_neighbor M π hπ b hb odd (u z)).unique (symm (hu z))
    rw [eq]
    exact symm (hu w)
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  apply Fintype.sum_equiv (Equiv.ofBijective u (Finite.injective_iff_bijective.mp inj))
  intro z
  have e := fix _ (hu z) (y * (L.factor v).incl (T.neighbor π b (u z)))
  rw [mul_assoc,← map_mul,mul_inv_cancel_left] at e
  exact e

open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

include J in
theorem ComplexHecke.iff_one (odd : AwayFromTwo v)
    (e : K₂ ≃+* ℂ) (W : Submodule ℂ (L.H → ℂ)) (ρ : Galois F →* GL (Fin 2) K₂) :
    ComplexHecke Z.norms e W ρ v ↔
    (Nonempty (Standard L v (Z.norms.n v)) → (∃ f ∈ W, f ≠ 0 ∧ sphericalFunction L v f) →
    (R).inertia v ≤ ρ.ker ∧
    ∃ M : Standard L v (Z.norms.n v),
    ∃ π : (v.adicCompletion F)ˣ, Valued.v π.val = WithZero.exp (-1 : ℤ) ∧
    ∃ b : ResidueField (v.adicCompletionIntegers F) → v.adicCompletionIntegers F,
      (∀ u, residue (v.adicCompletionIntegers F) (b u) = u) ∧
    ∃ f ∈ W, sphericalFunction L v f ∧ ∃ y, f y ≠ 0 ∧
    let A := (ρ ((R).frob v)).val
    let i := Norms.embedGL (N := Z.norms) M
    (∑ᶠ z : Option (ResidueField (v.adicCompletionIntegers F)),
      f (y * i (rep (O := (v.adicCompletionIntegers F).toSubring) b z * dilation π))) =
      e A.trace * f y ∧
    e A.det * f y = (v.asIdeal.absNorm : ℂ) * f (y * i (GeneralLinearGroup.scalar (Fin 2) π))) := by
  constructor
  · intro all std fix
    obtain ⟨ur,h⟩ := all std.some fix
    exact ⟨ur,std.some,h⟩
  intro one T fix
  obtain ⟨ur,M,a,ha,c,hc,f,hf,sp,y,ny,tr,det⟩ := one ⟨T⟩ fix
  refine ⟨ur,a,ha,c,hc,f,hf,sp,y,ny,?_,?_⟩
  · exact (T.same_values M a ha c hc odd f sp y).trans tr
  have scalar : Norms.embedGL (N := Z.norms) T (GeneralLinearGroup.scalar (Fin 2) a) =
      Norms.embedGL (N := Z.norms) M (GeneralLinearGroup.scalar (Fin 2) a) :=
    congrArg (L.factor v).incl ((J.standard_scalar T a).trans (J.standard_scalar M a).symm)
  rw [scalar]
  exact det

end
end ACSP.LocalGroups
