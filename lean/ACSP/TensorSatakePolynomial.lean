import ACSP.NormalizedSphericalFactor

/-! # The two roots of the arithmetic Frobenius polynomial -/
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


variable (sm : Smooth σ) (ad : Admissible σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    (ne : v ≠ p) (odd : AwayFromTwo v) (h : Nonempty (Standard L v (N.n v)))
    (sp : ∃ x : X, x ≠ 0 ∧ ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)


theorem spherical_tensor_polynomial (s : K₂ˣ) (sq : s.val ^ 2 = (v.asIdeal.absNorm : K₂)) :
    ∃ (W : Submodule K₂ X) (_ : Nontrivial W) (τ : L.G v →* W ≃ₗ[K₂] W),
      Smooth τ ∧ Admissible τ ∧ (∀ T, Stable τ T → T ≠ ⊥ → T = ⊤) ∧
      IsTensorFactor (L.factor v) σ τ ∧ Module.finrank K₂ (fixedSpace τ (L.K v).toSubgroup) = 1 ∧
      ∃ (χ ξ : (v.adicCompletion F)ˣ →* K₂ˣ),
        UnramifiedInduction (N := N) h.some τ s χ ξ ∧
        ∀ a : (v.adicCompletion F)ˣ, Valued.v a.val = WithZero.exp (-1 : ℤ) →
          satakePolynomial (N := N) sm ad irr ne odd h sp =
            (Polynomial.X - Polynomial.C (s.val * (χ a).val)) *
            (Polynomial.X - Polynomial.C (s.val * (ξ a).val)) := by
  let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
    Eventually.of_forall (fun _ => rfl)⟩
  have : LocallyCompactSpace L.H := box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (box.level.isOpen.mem_nhds box.level.one_mem)
  obtain ⟨x,nx,fix⟩ := id sp
  have hx : x ∈ fixedSpace (σ.comp (L.factor v).incl) (L.K v).toSubgroup := fix
  obtain ⟨W,nt,τ,sn,adτ,ir,ex,cover,factor⟩ := smooth_tensor_factor (L.factor v) σ
    (L.inclusion v) sm irr (U := L.K v) (isCompact_iff_compactSpace.mpr (L.compact v))
    hx nx (L.projection v) ad
  obtain ⟨T,_⟩ := (unique_satake (N := N) sm ad irr ne odd h sp).exists.choose_spec
  obtain ⟨D,ha,hb⟩ := restrict_borel (N := N) h.some T cover
  refine ⟨W,nt,τ,sn,adτ,ir,factor,spherical_line (N := N) h.some D ir ex,
    _,_,normalized_spherical (N := N) h.some D ir ex s,?_⟩
  intro a hv
  have half : halfAbsolute v s a = s⁻¹ := by simp [halfAbsolute,hv]
  rw [satake_uniformizer sm ad irr ne odd h sp T a hv]
  simp only [MonoidHom.mul_apply,MonoidHom.inv_apply,half,inv_inv,ha,hb,
    Units.val_mul,Units.val_inv_eq_inv_val,← mul_assoc,← sq,pow_two,mul_inv_cancel₀ s.ne_zero,one_mul]

end
end ACSP.LocalGroups
