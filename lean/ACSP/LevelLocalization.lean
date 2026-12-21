import ACSP.PrincipalLimit

/-!
# Vanishing of the localization of a smooth tower

It suffices to assume vanishing on a cofinal family of finite levels
for each parameter separately. A numerator is fixed at some level.
A denominator killing it there kills it in the direct limit.
-/
namespace ACSP.Picard
open Filter Topology
noncomputable section
variable {V Z k : Type} [CommRing Z] [Field k] [AddCommGroup V] [Module k V] [Module Z V]

omit [Module k V] in
theorem localized_union (θ : Z →+* k) (L : ℕ → Submodule Z V)
    (cover : ∀ x, ∀ᶠ n in atTop, x ∈ L n)
    (vanish : ∃ᶠ n in atTop, Subsingleton (LocalizationAt θ (L n))) :
    Subsingleton (LocalizationAt θ V) := by
  have kill (x : LocalizationAt θ V) : x = 0 := by
    induction x using LocalizedModule.induction_on with
    | _ v s =>
      obtain ⟨n,hn,hv⟩ := (vanish.and_eventually (cover v)).exists
      have eq : LocalizedModule.mk (⟨v,hv⟩ : L n) s = LocalizedModule.mk (0 : L n) s :=
        hn.elim _ _
      obtain ⟨a,ha⟩ := LocalizedModule.mk_eq.mp eq
      rw [← LocalizedModule.zero_mk s]
      exact LocalizedModule.mk_eq.mpr ⟨a,congrArg Subtype.val ha⟩
  exact ⟨fun x y => (kill x).trans (kill y).symm⟩

namespace Sim
variable {I : Type} {t : ℕ} [Fact t.Prime] (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V)
    (central : ∀ g (z : Z) x, ρ g (z • x) = z • ρ g x)

def levelModule (central : ∀ g (z : Z) x, ρ g (z • x) = z • ρ g x) (n : ℕ) :
    Submodule Z V where
  carrier := {x | ∀ g, Deep n g → ρ g x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy g hg := by rw [map_add,hx g hg,hy g hg]
  smul_mem' z _ hx g hg := by rw [central,hx g hg]

/-- These are exactly the vectors used for comparison with the ball quotient. -/
theorem levelModule_eq (n : ℕ) :
    (levelModule ρ central n : Set V) = Set.range (fun x : fullFixed n ρ => x.val.val) := by
  ext v
  constructor
  · intro hv
    have h : v ∈ fixed n ρ := by
      intro g hg
      apply hv g
      refine ⟨⟨0,?_⟩,hg.2⟩
      rw [hg.1]
      simp
    exact ⟨⟨⟨v,h⟩,hv⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact x.property

theorem level_cover (sm : ∀ x, IsLocallyConstant (fun g => ρ g x)) (x : V) :
    ∀ᶠ n in atTop, x ∈ levelModule ρ central n := by
  have h : {g | ρ g x = ρ 1 x} ∈ 𝓝 (1 : GroupAt ℚ_[t] I) := (sm x).eventually_eq 1
  rw [map_one] at h
  exact deep_small h

variable {W : Type} [Group W] [TopologicalSpace W] (q : ℕ)
    (N : Subgroup W)
    (α : (Torus ℚ_[t] I →* kˣ) → I → Fin 3 → W →* kˣ)
    (θ : (Torus ℚ_[t] I →* kˣ) → Z →+* k)

structure LevelSpectral (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) (q : ℕ)
    (N : Subgroup W) (α : (Torus ℚ_[t] I →* kˣ) → I → Fin 3 → W →* kˣ)
    (θ : (Torus ℚ_[t] I →* kˣ) → Z →+* k) : Prop where
  smooth : ∀ x, IsLocallyConstant (fun g => ρ g x)
  central : ∀ g (z : Z) x, ρ g (z • x) = z • ρ g x
  induction : InductionCompatibility ρ (upper ℚ_[t] I) diag (K t I) θ
  reciprocity : Reciprocity (fun _ => N) (direction (t := t) ℚ_[t] q) α
  vanishing : ∀ χ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant χ → RamifiedGeneric (fun _ => N) (α χ) →
    ∃ᶠ n in atTop, Subsingleton (LocalizationAt (θ χ) (levelModule ρ central n))

variable {ρ q N α θ}

theorem LevelSpectral.tower (s : LevelSpectral ρ q N α θ) :
    Spectral ρ (upper ℚ_[t] I) diag (K t I) (direction (t := t) ℚ_[t] q)
      (fun _ => N) α θ where
  smooth := s.smooth
  induction := s.induction
  reciprocity := s.reciprocity
  vanishing χ lc gen :=
    localized_union (θ χ) _ (level_cover ρ s.central s.smooth) (s.vanishing χ lc gen)

end Sim
end
end ACSP.Picard
