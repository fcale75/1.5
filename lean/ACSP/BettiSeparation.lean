import ACSP.BettiHecke
import ACSP.TranslateRelations

/-! # Separating a cohomology class from a principal-series function

Each relation is tested on a common finite cover. Coefficients can
depend on both vectors. No localization or centrality occurs in
the separation condition.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem
open Filter Weil Generation
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (S : PullSystem t I k B)
local notation "G" => GroupAt ℚ_[t] I
local notation "T" => Torus ℚ_[t] I

def separates (q : ℕ) (x : B q) (f : (G) → k) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → (G)) (c : J → k) (n : ℕ)
    (h : ∀ j, Admits n q (a j)),
    ∑ j, c j • S.pull (h j) x = 0 ∧ ∃ g, ∑ j, c j * f (g * a j) ≠ 0

def separationAt (χ : (T) →* kˣ) : Prop :=
    ∃ᶠ q : ℕ in atTop, ∀ x : B q,
      ∀ {V : Type} [AddCommGroup V] [Module k V] (σ : G →* V ≃ₗ[k] V), Smooth σ →
        (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
        ∀ y (A : Induced σ (upper ℚ_[t] I) diag (K t I) y), A.χ = χ →
        (∀ g ∈ fullLevel t I q, σ g y = y) → S.separates q x (A.f y)

def separation (ν : I → Fin 3 → kˣ) : Prop :=
  ∀ χ : (T) →* kˣ, IsLocallyConstant χ →
    RamifiedGeneric (fun _ => LocalInertia.weilWild t) ((splitParameter ν).characters χ) →
      S.separationAt χ

def separatesDistinct : Prop :=
  ∀ (m : ℕ) (χ : (T) →* kˣ), IsLocallyConstant χ →
    DistinctOnUnits χ (direction (t := t) ℚ_[t] m) → S.separationAt χ

theorem cannot_separate (q : ℕ) (x : B q) (Q : SimpleQuotient S.rep (S.inc q x))
    (A : Induced Q.σ (upper ℚ_[t] I) diag (K t I) (Q.N.mkQ (generator S.rep (S.inc q x)))) :
    ¬ S.separates q x (A.f (Q.N.mkQ (generator S.rep (S.inc q x)))) := by
  rintro ⟨J,_,a,c,n,h,zero,g,ne⟩
  apply ne
  apply Q.translate_relation a c A
  have e := congrArg (S.inc n) zero
  rw [map_sum,map_zero] at e
  simp only [map_smul,← S.apply_inc] at e
  exact e

set_option maxHeartbeats 700000 in
theorem no_quotient
    (v : S.Limit) (Q : SimpleQuotient S.rep v)
    (A : Induced Q.σ (upper ℚ_[t] I) diag (K t I) (Q.N.mkQ (generator S.rep v))) :
    ¬ S.separationAt A.χ := by
  intro sep
  obtain ⟨m,y,hy⟩ := Module.DirectLimit.exists_of v
  obtain ⟨q,H,le⟩ := (sep.and_eventually (eventually_ge_atTop m)).exists
  have e : ∃ x, S.inc q x = v := ⟨S.res m q le y,(S.inc_res le y).trans hy⟩
  obtain ⟨x,rfl⟩ := e
  exact S.cannot_separate q x Q A (H x Q.σ (Q.smooth S.smooth) Q.irreducible _ A rfl
    (fun g hg => by rw [Q.act]; exact congrArg Q.N.mkQ (Subtype.ext (S.fixed hg x))))

end
end ACSP.Picard.Sim.Ball.PullSystem
