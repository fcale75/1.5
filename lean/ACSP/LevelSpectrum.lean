import ACSP.HeckeSeparation

/-! # Finite Hecke algebras suffice for the local comparison

At level q take a commutative algebra acting through Hecke operators.
The comparison is needed only for principal-series vectors for which
the three values of the inducing character in each factor are distinct.
The normalization may depend on the inducing character.
-/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter Weil Generation LocalInertia
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k : Type} [Fintype I] [Field k]
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I

structure LevelSpectrum (p : ℕ) [Fact p.Prime] (J R : Type) [Fintype J] [Field R] where
  Z : Type
  [ringZ : CommRing Z]
  op : ∀ q, Z →+* hecke (fullLevel p J q) R
  eval : (weil p →* GroupAt R J) → Z →+* R
  principal : ∀ m (χ : Torus ℚ_[p] J →* Rˣ), IsLocallyConstant χ →
    DistinctOnUnits χ (direction (t := p) ℚ_[p] m) →
    ∃ (μ : Rˣ) (ν : J → Fin 3 → Rˣ),
      ∀ q, ∀ {V : Type} [AddCommGroup V] [Module R V]
      (σ : GroupAt ℚ_[p] J →* V ≃ₗ[R] V), Smooth σ →
      (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
      ∀ y (A : Induced σ (upper ℚ_[p] J) diag (K p J) y), A.χ = χ →
      ∀ (fix : ∀ g ∈ fullLevel p J q, σ g y = y) z,
      eval (toralImage (normalized μ ν χ)) z ≠ 0 →
        evaluate σ fix ((op q z).val (origin p J R q)) ≠ 0

attribute [local instance] LevelSpectrum.ringZ SpectralData.ringZ

def LevelSpectrum.ofSpectral (P : SpectralData t I k) : LevelSpectrum t I k where
  Z := P.Z
  op q := specialize (fullLevel t I q) P.center (full_open q)
  eval := P.eval
  principal := by
    intro m χ _ _
    refine ⟨P.μ,P.ν,?_⟩
    intro q V _ _ σ sm irr y A e fix z nz
    subst χ
    have ny : y ≠ 0 := by
      obtain ⟨a,_,ha⟩ := A.witness
      intro h
      exact ha (congrFun ((congrArg A.f h).trans (map_zero A.f)) a)
    have r := fixed_action (fullLevel t I q) (full_open q) P.center σ sm z fix
    rw [P.principal σ sm irr y A z y] at r
    exact ne_of_eq_of_ne r.symm (smul_ne_zero nz ny)

variable {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent)

def LevelSpectrum.vanishing (P : LevelSpectrum t I k) (d : S.Descent) : Prop :=
  ∀ η : (T) →* kˣ, GenericRegular η →
    (∃ w ∈ weilWild t, torusParameter η w ≠ 1) →
    ∃ᶠ q : ℕ in atTop, d.localizedZero q (P.op q) (P.eval (toralImage η))

theorem LevelSpectrum.separates [Nonempty I] (P : LevelSpectrum t I k)
    (tk : (t:k) ≠ 0) (van : P.vanishing d) : S.separatesDistinct := by
  intro m χ lc dist
  obtain ⟨μ,ν,pr⟩ := P.principal m χ lc dist
  let _ : (weilWild t).Normal := weil_normal
  let _ : CompactSpace (weilWild t) := weil_compact
  have gen : RamifiedGeneric (fun _ => weilWild t) ((splitParameter ν).characters χ) := by
    apply ramified_generic_of_distinct _ ((splitParameter ν).reciprocity m) lc dist
    intro i U
    obtain ⟨n,h⟩ := weil_powers U
    rw [Subgroup.index_eq_card] at h
    rw [h,Nat.cast_pow]
    exact pow_ne_zero _ tk
  apply (van _ (normalized_regular μ ν χ lc gen) (normalized_ramified μ ν χ gen)).mono
  intro q h x V _ _ σ sm irr y A e fix
  exact d.separates_of_localization q σ fix (P.op q) _ A x h (pr q σ sm irr y A e fix)

theorem LevelSpectrum.vanishing_iff (P : SpectralData t I k) :
    (LevelSpectrum.ofSpectral P).vanishing d ↔ d.finiteVanishing P := by
  unfold LevelSpectrum.vanishing PullSystem.Descent.finiteVanishing
  have same (θ : P.Z →+* k) (n : ℕ) :
      d.localizedZero n ((LevelSpectrum.ofSpectral P).op n) θ ↔ d.finiteZero P θ n := by
    have eq : d.specializeLevel n ((LevelSpectrum.ofSpectral P).op n) = d.levelAct P n :=
      d.agreement n P
    let F (a : P.Z →+* Module.End k (B n)) : Prop :=
      letI : Module P.Z (B n) := Module.compHom (B n) a
      Subsingleton (LocalizationAt θ (B n))
    exact Iff.of_eq (congrArg F eq)
  constructor
  · intro h η gen wild
    exact (h η gen wild).mono (fun n hn => (same (P.eval (toralImage η)) n).mp hn)
  intro h η gen wild
  exact (h η gen wild).mono (fun n hn => (same (P.eval (toralImage η)) n).mpr hn)

end
end ACSP.Picard.Sim.Ball
