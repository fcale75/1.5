import ACSP.ComparedCohomology

/-! # Finite-level comparison suffices even if the target has no descent theorem -/
namespace ACSP.Picard.Sim.Ball
open Filter CosetInduction
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {A : ℕ → Type} [∀ q, AddCommGroup (A q)] [∀ q, Module k (A q)]
    {S : PullSystem t I k A} {V : Type} [AddCommGroup V] [Module k V]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}
attribute [local instance] SpectralData.ringZ
local notation "G" => GroupAt ℚ_[t] I

variable {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {T : PullSystem t I k B}

/-- The comparison at level q is required only when that level is neat,
compact open and pro-t. Naturality refers to pullback at finite levels. -/
structure FiniteComparison (S : PullSystem t I k A) (T : PullSystem t I k B) where
  map : ∀ q, NeatProLevel (fullLevel t I q) → A q →ₗ[k] B q
  injective : ∀ q h, Function.Injective (map q h)
  natural : ∀ {n q : ℕ} {a : GroupAt ℚ_[t] I} (h : Admits n q a) hn hq x,
    map n hn (S.pull h x) = T.pull h (map q hq x)

namespace FiniteComparison
variable (f : FiniteComparison S T) (d : S.Descent)

include d in
theorem detect (q : ℕ) (h : NeatProLevel (fullLevel t I q)) :
    Function.Injective ((T.inc q).comp (f.map q h)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change T.inc q (f.map q h x) = 0 at hx
  obtain ⟨n,le,e⟩ := (T.inc_zero _ hx).exists
  have res : S.res q n le x = 0 := f.injective n (full_neat_pro n)
    ((f.natural (Admits.refine le) (full_neat_pro n) h x).trans (e.trans (map_zero _).symm))
  apply d.inj q
  rw [← S.inc_res le,res,map_zero,map_zero]

def toTower : NeatComparison S T.rep where
  compare q h := (T.inc q).comp (f.map q h)
  injective := f.detect d
  natural := by
    intro n q a h hn hq x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,f.natural]
    exact (T.apply_inc h _).symm

def cohomology : ComparedCohomology S where
  space := T.Limit
  action := T.rep
  smooth := T.smooth
  comparison := f.toTower d

include f d in
theorem transfer {P : SpectralData t I k} (v : P.vanishes T) :
    ∃ C : ComparedCohomology S, C.vanishes P := ⟨f.cohomology d,v⟩

end FiniteComparison

end
end ACSP.Picard.Sim.Ball

