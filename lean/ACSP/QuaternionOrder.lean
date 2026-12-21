import ACSP.PlaneLocalActions

/-!
# Local units, scalar ideles and rational points

The integral order is the span of 1, i, j and ij away from finitely
many primes. Every rational quaternion and its inverse are integral
there after also omitting the denominators of their coefficients.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {Y : AmbientPlane B d M}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

def integralCoefficients (B : QuaternionModel F D) (v : Pl) (z : B.completed v) : Prop :=
  z.re ∈ v.adicCompletionIntegers F ∧ z.imI ∈ v.adicCompletionIntegers F ∧
    z.imJ ∈ v.adicCompletionIntegers F ∧ z.imK ∈ v.adicCompletionIntegers F

theorem integral_rational (B : QuaternionModel F D) (z : D) :
    ∀ᶠ v in cofinite, integralCoefficients B v (B.toLocal (algebraMap F (v.adicCompletion F)) z) := by
  have h (a : F) : ∀ᶠ v : Pl in cofinite, algebraMap F (v.adicCompletion F) a ∈
      v.adicCompletionIntegers F := (algebraMap F 𝔸ᶠ[F] a).eventually
  filter_upwards [h (B.equiv z).re,h (B.equiv z).imI,h (B.equiv z).imJ,h (B.equiv z).imK]
    with v hr hi hj hk
  exact ⟨hr,hi,hj,hk⟩

theorem integral_scalar (B : QuaternionModel F D) (v : Pl) {a : v.adicCompletion F}
    (h : a ∈ v.adicCompletionIntegers F) :
    integralCoefficients B v (algebraMap _ (B.completed v) a) :=
  ⟨h,(v.adicCompletionIntegers F).zero_mem,(v.adicCompletionIntegers F).zero_mem,
    (v.adicCompletionIntegers F).zero_mem⟩

structure LocalAlgebras (B : QuaternionModel F D) (P : LocalGroups.LocalNorms (F := F) L) where
  model : ∀ v, L.G v ≃ₜ* (B.completed v)ˣ
  norm : ∀ v g, algebraMap (v.adicCompletion F) (B.completed v) (P.norms.n v g).val =
    (model v g).val * star (model v g).val
  order : ∀ᶠ v in cofinite, ∀ g, g ∈ L.K v ↔
    integralCoefficients B v (model v g).val ∧ integralCoefficients B v (model v g).inv

namespace LocalAlgebras
variable (J : LocalAlgebras B P)

def rational (v : Pl) : Dˣ →* L.G v :=
  (J.model v).symm.toMulEquiv.toMonoidHom.comp
    (Units.map (B.toLocal (algebraMap F (v.adicCompletion F))).toMonoidHom)

theorem rational_apply (v : Pl) (x : Dˣ) :
    J.model v (J.rational v x) =
      Units.map (B.toLocal (algebraMap F (v.adicCompletion F))).toMonoidHom x :=
  (J.model v).apply_symm_apply _

theorem rational_integral (x : Dˣ) : ∀ᶠ v in cofinite, J.rational v x ∈ L.K v := by
  filter_upwards [J.order,integral_rational B x.val,integral_rational B x.inv] with v h a b
  rw [h,J.rational_apply]
  exact ⟨a,b⟩

theorem norm_rational (v : Pl) (x : Dˣ) :
    P.norms.n v (J.rational v x) = localization v (B.normUnits x) := by
  apply Units.ext
  apply (algebraMap (v.adicCompletion F) (B.completed v)).injective
  rw [J.norm,J.rational_apply]
  let f := algebraMap F (v.adicCompletion F)
  change B.toLocal f x.val * star (B.toLocal f x.val) =
    algebraMap _ (B.completed v) (f (B.nrd x.val))
  rw [← B.local_scalar, B.nrd_scalar,map_mul,B.local_star]

def scalar (v : Pl) : (v.adicCompletion F)ˣ →* L.G v :=
  (J.model v).symm.toMulEquiv.toMonoidHom.comp
    (Units.map (algebraMap (v.adicCompletion F) (B.completed v)).toMonoidHom)

theorem scalar_apply (v : Pl) (x : (v.adicCompletion F)ˣ) :
    J.model v (J.scalar v x) =
      Units.map (algebraMap (v.adicCompletion F) (B.completed v)).toMonoidHom x :=
  (J.model v).apply_symm_apply _

theorem scalar_integral : ∀ᶠ v in cofinite, Set.MapsTo (J.scalar v) (localUnits v) (L.K v) := by
  filter_upwards [J.order] with v h
  intro x hx
  change J.scalar v x ∈ L.K v
  rw [h,J.scalar_apply]
  exact ⟨integral_scalar B v hx.1,integral_scalar B v hx.2⟩

open scoped Quaternion in
private theorem cont_scalar {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    (a b : K) : Continuous (algebraMap K ℍ[K,a,b]) := continuous_algebraMap _ _

theorem scalar_continuous (v : Pl) : Continuous (J.scalar v) :=
  (J.model v).symm.continuous.comp (Units.continuous_map
    (f := (algebraMap (v.adicCompletion F) (B.completed v)).toMonoidHom)
    (cont_scalar _ _))

theorem scalar_central (v : Pl) : (J.scalar v).range ≤ Subgroup.center (L.G v) := by
  rintro _ ⟨x,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply (J.model v).injective
  rw [map_mul,map_mul,J.scalar_apply]
  exact Units.ext (Algebra.commutes x.val (J.model v g).val).symm

theorem scalar_rational (v : Pl) (a : Fˣ) :
    J.scalar v (localization v a) = J.rational v (scalarUnits F D a) := by
  apply (J.model v).injective
  rw [J.scalar_apply,J.rational_apply]
  exact Units.ext (B.local_scalar (algebraMap F (v.adicCompletion F)) a.val).symm

def points : LocalGroups.Points B P.norms where
  j := J.rational
  integral := J.rational_integral
  norm := J.norm_rational
  s := J.scalar
  ct := J.scalar_continuous
  center := J.scalar_central
  image := J.scalar_integral
  agrees := J.scalar_rational

end LocalAlgebras
end
end ACSP.Arithmetic
