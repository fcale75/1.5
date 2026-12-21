import ACSP.SymmetryValuation

/-! # Independence of the local double coset from matrix coordinates -/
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
variable (P : Points B N)
local notation "G" => P.diagonal.range


open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open ClassSet.Neighbor
variable {X : Type} [AddCommGroup X] [Module K₂ X]
    {σ : L.H →* X ≃ₗ[K₂] X} {ρ : Galois F →* GL (Fin 2) K₂}
    {v : HeightOneSpectrum (𝓞 F)}

open WithZero SplitCoordinates
local notation "K" => v.adicCompletion F
local notation "O" => ValuationSubring.toSubring (v.adicCompletionIntegers F)
local notation "G₂" => GL (Fin 2) (K)
local notation "D₁" => scaling (K)
local notation "J₁" => scaling (K) (-1)
local notation "Δ" => GeneralLinearGroup.det

theorem same_neighbor (odd : AwayFromTwo v) (e : G₂ ≃* G₂)
    (det : ∀ g, Δ (e g) = Δ g) (int : ∀ g, integralGL O g → integralGL O (e g))
    (π : (K)ˣ) (hv : Valued.v π.val = exp (-1 : ℤ)) :
    ∃ k l : G₂, integralGL O k ∧ integralGL O l ∧ e (D₁ π) = k * D₁ π * l := by
  let _ : IsLocalRing O := inferInstanceAs (IsLocalRing (v.adicCompletionIntegers F))
  have two : IsUnit (2 : O) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    have nz := mt (LocalHamilton.reduce_zero v 2).mp ((awayFromTwo_iff v).mp odd)
    rwa [map_ofNat] at nz
  have d (a : (K)ˣ) : Δ (D₁ a) = a := by
    apply Units.ext
    simp [scaling,dilation,Sp.Line.scale,GeneralLinearGroup.val_det_apply,det_fin_two]
  have j : integralGL O J₁ :=
    scaling_integral ((O).neg_mem (O).one_mem) ((O).neg_mem (O).one_mem)
  have s : (e J₁).val.det = -1 := by
    rw [← GeneralLinearGroup.val_det_apply,det,d]
    rfl
  have sq : e J₁ * e J₁ = 1 := by rw [← map_mul,← map_mul,neg_mul_neg,one_mul,map_one,map_one]
  obtain ⟨g,hg,c⟩ := integral_involution two (int _ j) sq s
  let f := e.trans (MulAut.conj g⁻¹)
  have form (x) : f x = g⁻¹ * e x * g := by simp [f]
  have sign : f J₁ = J₁ := by rw [form,mul_assoc,c,inv_mul_cancel_left]
  have fix (x) (hx : integralGL O x) : integralGL O (f x) := by
    rw [form]
    exact integral_product (integral_product (integral_inverse hg) (int _ hx)) hg
  have t := (scaling_commute π (-1)).map f
  rw [sign] at t
  obtain ⟨a,b,eq⟩ := sign_centralizer t
  have dp : Δ (f (D₁ π)) = π := by
    rw [form,map_mul,map_mul,map_inv,det,d,mul_comm _ (Δ g),← mul_assoc,mul_inv_cancel,one_mul]
  rw [eq] at dp
  have prim := primitive_ratio f sign fix π (Norms.generator_uniformizer π hv) eq
  obtain ⟨k,l,hk,hl,h⟩ := diagonal_neighbor dp
    (primitive_valuations hv ((scaling_det a b).symm.trans dp) prim)
  refine ⟨g*k,l*g⁻¹,integral_product hg hk,integral_product hl (integral_inverse hg),?_⟩
  rw [form,h] at eq
  rw [mul_assoc g k,mul_assoc g,← mul_assoc (k * D₁ π),← eq]
  group

theorem Standard.same_coset {n : L.G v →* (K)ˣ} (M T : Standard L v n)
    (odd : AwayFromTwo v) :
    ∃ k l : L.G v, k ∈ L.K v ∧ l ∈ L.K v ∧ M.direction = k * T.direction * l := by
  let e := M.chart.toMulEquiv.trans T.chart.toMulEquiv.symm
  have h (g : G₂) : T.chart (e g) = M.chart g := T.chart.apply_symm_apply _
  have d (g : G₂) : Δ (e g) = Δ g := by rw [← T.det,h,M.det]
  have int (g : G₂) : integralGL O g → integralGL O (e g) := by
    rw [← M.integral,← T.integral,h]
    exact id
  obtain ⟨k,l,hk,hl,dir⟩ := same_neighbor odd e d int
    (Standard.exists_uniformizer v (F := F)).choose (Standard.exists_uniformizer v).choose_spec
  refine ⟨T.chart k,T.chart l,(T.integral _).mpr hk,(T.integral _).mpr hl,?_⟩
  have eq := congrArg T.chart dir
  rw [h,map_mul,map_mul] at eq
  exact eq

end
end ACSP.LocalGroups
