import ACSP.HilbertSplitTransfer

/-! # Applying local-global compatibility to the transferred family

The Galois theorem sees only the family of GL₂ factors. On geometric
Frobenius its normalization differs from the unitary one by q^(1/2).
It has no such twist on inertia. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

open scoped Matrix
open QuadraticForms
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- A fixed vector is necessary here. An unramified induction can also
contain a twist of Steinberg, with nonzero monodromy. -/
def GLFactor.spherical (π : GLFactor v) : Prop :=
  ∃ x : π.V, x ≠ 0 ∧ ∀ g, integralGL (v.adicCompletionIntegers F).toSubring g → π.act g x = x

/-- Unramified principal series in the unitary normalization of local Langlands. -/
def PrincipalParameter (ll : Correspondence F) : Prop :=
  ∀ (w : Pl) (π : GLFactor w) (s : ℂˣ),
    s.val = (Real.sqrt (w.asIdeal.absNorm : ℝ) : ℂ) →
    π.spherical → ∀ χ ξ, π.principal s χ ξ →
      (ll w π).inertial = 1 ∧ (ll w π).monodromy = 0 ∧
      ∀ u : (w.adicCompletion F)ˣ, Valued.v u.val = WithZero.exp (-1 : ℤ) →
        ∃ c : G, (ll w π).frobenius.val =
          c.val * diagonal ![(χ u).val,(ξ u).val] * (c⁻¹).val

/-- Matrix form of the restrictions of Frobenius-semisimplified compatibility.
The Frobenius comparison is needed only for zero monodromy. -/
def LocalOperators.matchesGalois (P : LocalOperators v)
    (e : K₂ ≃+* ℂ) (ρ : Galois F →* GL (Fin 2) K₂) : Prop :=
  ∃ (c : G) (t : inertia (K) → ℂ),
    (∀ g, e.toRingHom.mapMatrix (((arithmeticPrimes F).onInertia v ρ) g).val =
      c.val * ((P.inertial g).val * (1 + t g • P.monodromy)) * (c⁻¹).val) ∧
    (P.monodromy = 0 → ∃ U : M, IsNilpotent U ∧ Commute P.frobenius.val U ∧
      e.toRingHom.mapMatrix (ρ ((arithmeticPrimes F).decomposition v P.lift)).val =
        c.val * (((Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ) • P.frobenius.val) *
          (1 + U)) * (c⁻¹).val)

/-- The discrete series case of Newton, Theorem 1.1, projected to finite
places away from 2. The set consists of parallel weight two cuspidal forms. -/
def HilbertCompatibility (forms : Set (FiniteFactors F))
    (ll : Correspondence F) (e : K₂ ≃+* ℂ) : Prop :=
  ∀ π ∈ forms, ∃ ρ : Galois F →* GL (Fin 2) K₂,
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    ∀ w : Pl, AwayFromTwo w → (ll w (π w)).matchesGalois e ρ

variable {P : LocalOperators v} {e : K₂ ≃+* ℂ} {ρ : Galois F →* GL (Fin 2) K₂}

theorem LocalOperators.matchesGalois.inertia_eq (h : P.matchesGalois e ρ) :
    InertiaFormula e ((arithmeticPrimes F).onInertia v ρ) P.inertial P.monodromy := by
  obtain ⟨c,t,i,_⟩ := h
  exact ⟨P.square,P.comm,c,t,i⟩

theorem LocalOperators.matchesGalois.at_frobenius (h : P.matchesGalois e ρ)
    (zero : P.monodromy = 0) (s : ℂˣ) (pos : s.val = (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ)) :
    FrobeniusFormula e (ρ ((arithmeticPrimes F).decomposition v P.lift))
      (GeneralLinearGroup.scalar (Fin 2) s * P.frobenius) := by
  obtain ⟨c,_,_,f⟩ := h
  obtain ⟨U,nil,comm,eq⟩ := f zero
  have scale : (GeneralLinearGroup.scalar (Fin 2) s * P.frobenius).val = s.val • P.frobenius.val := by
    rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal,Matrix.smul_mul,Matrix.one_mul]
  refine ⟨c,U,nil,?_,?_⟩
  · rw [scale]
    exact comm.smul_left _
  rw [scale,pos]
  exact eq

variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
    {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)

variable {X : Type} [AddCommGroup X] [Module ℂ X] (σ : L.H →* X ≃ₗ[ℂ] X)

variable {J σ} {π : GLFactor v} {ll : Correspondence F}
set_option maxHeartbeats 2600000

theorem splitTransfer.fixed (h : splitTransfer J σ π)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) {s : ℂˣ} {a b : ℂ}
    (roots : sphericalRoots J σ v s a b) : π.spherical := by
  obtain ⟨δ,_,lev,Y,_,_,_,τ,_,_,simple,fac,⟨x,hx,nx⟩,_⟩ := roots
  obtain ⟨i,act⟩ := h.compare ir δ fac simple
  refine ⟨i x,fun eq => nx (i.injective (eq.trans (map_zero i).symm)),?_⟩
  intro g hg
  obtain ⟨a,rfl⟩ := (chart J δ).surjective g
  rw [← act,hx a ((lev a).mpr hg)]

theorem splitTransfer.spherical (h : splitTransfer J σ π)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤) (law : PrincipalParameter ll)
    (comp : (ll v π).matchesGalois e ρ) : sphericalWD J σ e ρ v := by
  intro s a b roots
  obtain ⟨pos,χ,ξ,ind,u,hu,rfl,rfl⟩ := h.principal ir roots
  obtain ⟨unr,zero,ev⟩ := law v π s pos (h.fixed ir roots) χ ξ ind
  obtain ⟨c,diag⟩ := ev u hu
  have i := comp.inertia_eq
  rw [unr,zero] at i
  refine ⟨i,_,_,(ll v π).geometric,?_,?_,comp.at_frobenius zero s pos⟩
  · rw [diag,trace_units_conj]
    simp
  rw [diag]
  have det : ∀ A : M, (c.val * A * (c⁻¹).val).det = A.det := by
    intro A
    rw [det_mul,det_mul,mul_right_comm,← det_mul,Units.mul_inv,det_one,one_mul]
  rw [det]
  simp

end
end ACSP.LocalGroups
