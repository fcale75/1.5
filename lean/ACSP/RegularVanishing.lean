import ACSP.RegularToralParameter
import ACSP.DomainVanishing

/-! # Localizing at the parameter of a normalized torus character

The same evaluation of the spectral center occurs on both sides.
The vanishing input is only needed for a ramified generic regular
toral parameter. No criterion in terms of individual entries is
required of that theorem.
-/
namespace ACSP.Picard.Sim
open Ball LocalInertia Filter Topology
open scoped Classical
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime]
local notation "T" => Torus ℚ_[t] I
local notation "W" => weil t
variable [Fintype I] {A : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]

/-- The local spectral input, independent of level away from t.
Evaluation is used only at parameters factoring through the diagonal torus. -/
structure SpectralData (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  μ : kˣ
  ν : I → Fin 3 → kˣ
  eval : (weil t →* GroupAt k I) → Z →+* k
  principal : center.PrincipalSeries (upper ℚ_[t] I) diag (K t I)
    (fun ξ => eval (toralImage (normalized μ ν ξ)))

attribute [local instance] SpectralData.ringZ

def SpectralData.vanishes (P : SpectralData t I k) (S : PullSystem t I k A) : Prop :=
  letI : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  ∀ η : (T) →* kˣ, GenericRegular η →
    (∃ w ∈ weilWild t, torusParameter η w ≠ 1) →
    Subsingleton (LocalizationAt (P.eval (toralImage η)) S.Limit)

def SpectralData.split [Nonempty I] (P : SpectralData t I k) {S : PullSystem t I k A}
    (van : P.vanishes S) : SplitVanishing S where
  Z := P.Z
  center := P.center
  ν := P.ν
  θ ξ := P.eval (toralImage (normalized P.μ P.ν ξ))
  principal := P.principal
  vanishing := fun ξ lc gen => van _ (normalized_regular P.μ P.ν ξ lc gen)
    (normalized_ramified P.μ P.ν ξ gen)

theorem regular_vanishing [Nonempty I] (P : SpectralData t I k) {S : PullSystem t I k A}
    (van : P.vanishes S) : Nonempty (SplitVanishing S) := ⟨P.split van⟩

end
end ACSP.Picard.Sim
