import ACSP.AdelicNorm
import ACSP.ScalarIdeles

/-! # Rational and scalar points built from the local maps -/
namespace ACSP.LocalGroups
open Filter Topology RestrictedProduct NumberField IsDedekindDomain FiniteIdeles ClassSet Hermitian
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]

structure Points (B : QuaternionModel F D) (N : Norms (F := F) L) where
  j : ∀ v, Dˣ →* L.G v
  integral : ∀ x, ∀ᶠ v in cofinite, j v x ∈ L.K v
  norm : ∀ v x, N.n v (j v x) = localization v (B.normUnits x)
  s : ∀ v, (v.adicCompletion F)ˣ →* L.G v
  ct : ∀ v, Continuous (s v)
  center : ∀ v, (s v).range ≤ Subgroup.center (L.G v)
  image : ∀ᶠ v in cofinite, Set.MapsTo (s v) (localUnits v) (L.K v)
  agrees : ∀ v a, s v (localization v a) = j v (scalarUnits F D a)

namespace Points
variable (P : Points B N)

def diagonal : Dˣ →* L.H where
  toFun x := RestrictedProduct.mk (fun v => P.j v x) (P.integral x)
  map_one' := by
    apply RestrictedProduct.ext
    exact fun v => map_one (P.j v)
  map_mul' x y := by
    apply RestrictedProduct.ext
    exact fun v => map_mul (P.j v) x y

theorem rational_norm (x : Dˣ) :
    N.ν (P.diagonal x) = (data F).δ (B.normUnits x) := by
  apply (coordinates F).injective
  apply RestrictedProduct.ext
  exact fun v => P.norm v x

def scalar : Adˣ →* L.H :=
  (mapAlongMonoidHom (fun v : Pl => (v.adicCompletion F)ˣ) L.G
    (B₁ := localUnits) (B₂ := L.K) (𝓕₁ := cofinite) (𝓕₂ := cofinite)
    id tendsto_id P.s P.image).comp (coordinates F).toMonoidHom

theorem scalar_continuous : Continuous P.scalar :=
  (mapAlong_continuous (fun v : Pl => (v.adicCompletion F)ˣ) L.G
    (A₁ := fun v => (localUnits v : Set (v.adicCompletion F)ˣ))
    (A₂ := fun v => (L.K v : Set (L.G v))) (𝓕₁ := cofinite) (𝓕₂ := cofinite)
    id tendsto_id (fun v => P.s v) P.image P.ct).comp (coordinates_continuous F)

theorem central : P.scalar.range ≤ Subgroup.center L.H := by
  rintro _ ⟨x,rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply RestrictedProduct.ext
  intro v
  exact Subgroup.mem_center_iff.mp (P.center v ⟨component v x,rfl⟩) (y v)

def scalars : ScalarIdeles P.diagonal F where
  s := P.scalar
  cont := P.scalar_continuous
  central := P.central
  rational a := by
    apply RestrictedProduct.ext
    exact fun v => P.agrees v a

end Points
end
end ACSP.LocalGroups
