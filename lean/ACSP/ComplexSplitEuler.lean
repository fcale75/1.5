import ACSP.HeckeDepthTransfer
import ACSP.PlaceTensorExistence

/-! # The spherical polynomial of a complex local tensor factor

For the unnormalized upper triangular functional with characters
α and β, the two arithmetic roots are Q α(π) and β(π). The statement
does not use a global level or a choice of eigenform. -/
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


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

namespace HeckeDataAt
variable {v : HeightOneSpectrum (𝓞 F)} {X : Type} [AddCommGroup X] [Module ℂ X] (σ : L.H →* X ≃ₗ[ℂ] X)
    (h : HeckeDataAt p)

def splitEuler (N : Norms (F := F) L) (v : Pl) : Prop :=
  ∀ M : Standard L v (N.n v),
  ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
    (τ : L.G v →* Y ≃ₗ[ℂ] Y), Smooth τ → Admissible τ →
    (∀ U, Stable τ U → U ≠ ⊥ → U = ⊤) →
    IsTensorFactor (L.factor v) σ τ →
    (∃ y ∈ fixedSpace τ (L.K v).toSubgroup, y ≠ 0) →
    ∀ T : BorelTest M.chart.toMonoidHom τ, v ∈ h.good ∧
      ∀ a : (v.adicCompletion F)ˣ, Valued.v a.val = WithZero.exp (-1 : ℤ) →
        h.polynomial v =
         (Polynomial.X - Polynomial.C ((v.asIdeal.absNorm : ℂ) * (T.α a).val)) *
         (Polynomial.X - Polynomial.C (T.β a).val)

variable {h σ}

theorem coefficients {a b : ℂ} (eq : h.polynomial v =
    (Polynomial.X - Polynomial.C ((v.asIdeal.absNorm : ℂ)*a)) *
    (Polynomial.X - Polynomial.C b)) :
    h.a v = (v.asIdeal.absNorm : ℂ) * a + b ∧ (h.central v).val = a*b := by
  have z := congrArg (Polynomial.eval (0 : ℂ)) eq
  have o := congrArg (Polynomial.eval (1 : ℂ)) eq
  simp [polynomial] at z o
  constructor
  · linear_combination z - o
  apply mul_left_cancel₀ (show (v.asIdeal.absNorm : ℂ) ≠ 0 from
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))
  linear_combination z

set_option maxHeartbeats 1100000 in
theorem splitEuler.on_global (sm : Smooth σ) (ad : Admissible σ)
    (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {x : X} (nx : x ≠ 0) (fx : ∀ g ∈ L.K v, σ ((L.factor v).incl g) x = x)
    (M : Standard L v (N.n v)) (T : BorelTest (Norms.embedGL (N := N) M) σ)
    (matchAt : h.splitEuler σ N v)
    (a : (v.adicCompletion F)ˣ) (ha : Valued.v a.val = WithZero.exp (-1 : ℤ)) :
    v ∈ h.good ∧ h.a v = (v.asIdeal.absNorm : ℂ) * (T.α a).val + (T.β a).val ∧
      (h.central v).val = (T.α a).val * (T.β a).val := by
  let box : L.Box := ⟨L.K,fun i => isCompact_iff_compactSpace.mpr (L.compact i),
    Eventually.of_forall (fun _ => rfl)⟩
  have : LocallyCompactSpace L.H := box.level_compact.locallyCompactSpace_of_mem_nhds_of_group
    (box.level.isOpen.mem_nhds box.level.one_mem)
  have hx : x ∈ fixedSpace (σ.comp (L.factor v).incl) (L.K v).toSubgroup := fx
  obtain ⟨Y,nt,τ,sn,adm,ir,ex,cover,factor⟩ := smooth_tensor_factor (L.factor v) σ
    (L.inclusion v) sm irr (U := L.K v) (isCompact_iff_compactSpace.mpr (L.compact v))
    hx nx (L.projection v) ad
  obtain ⟨l,eq,nz⟩ : ∃ l : Y →ₗ[ℂ] X, (∀ g y, l (τ g y) = σ ((L.factor v).incl g) (l y)) ∧
      T.f.comp l ≠ 0 := by
    by_contra! no
    have sub : copies (L.factor v) σ τ ≤ T.f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,_,eq,y,rfl⟩
      exact DFunLike.congr_fun (no l eq) y
    exact T.nz (LinearMap.ext fun y => sub (by rw [cover]; trivial))
  let D : BorelTest M.chart.toMonoidHom τ := {
    f := T.f.comp l
    nz := nz
    α := T.α
    β := T.β
    upper := by
      intro g a b z h₁ h₂ y
      rw [LinearMap.comp_apply,eq]
      exact T.upper g a b z h₁ h₂ _ }
  obtain ⟨good,poly⟩ := matchAt M τ sn adm ir factor ex D
  exact ⟨good,coefficients (poly a ha)⟩

end HeckeDataAt
end
end ACSP.LocalGroups
