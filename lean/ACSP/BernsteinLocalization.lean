import ACSP.PrincipalBernsteinCharacter
import ACSP.LevelSpectrum

/-! # Localizing finite level cohomology at an ordinary Bernstein character

No parameter occurs in the definition. Vanishing at a spectral parameter
implies this vanishing if the spectral denominators remain nonzero
on the principal series. The converse implication is not needed.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open Filter CosetInduction LocalInertia
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (tk : (t:k) ≠ 0)
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I
local notation "C" => PrincipalHecke.center (allLevels t I k)
local notation "Z" => bernstein t I k

def bernsteinVanishing : Prop :=
  ∀ (m : ℕ) (χ : Torus F I →* kˣ), IsLocallyConstant χ →
    ∀ reg : DistinctOnUnits χ (direction (t := t) F m),
    ∀ [Nontrivial (Principal.space (upper F I) diag χ)],
      ∃ᶠ q in atTop, d.localizedZero q ((allLevels t I k).op q) (principalCharacter tk m reg)

theorem enlarge_action {R H V : Type} [CommRing R] [CommRing H]
    [AddCommGroup V] [Module R V] [Module H V]
    (θ : R →+* k) (φ : H →+* k) (ι : R →+* H)
    (test : ∀ z, θ z ≠ 0 → φ (ι z) ≠ 0) (same : ∀ z (x : V), ι z • x = z • x)
    (van : Subsingleton (LocalizationAt θ V)) : Subsingleton (LocalizationAt φ V) := by
  have zero (y : LocalizationAt φ V) : y = 0 := by
    induction y using LocalizedModule.induction_on with
    | _ x s =>
      have eq : LocalizedModule.mk x (1 : denominators θ) = LocalizedModule.mk (0 : V) 1 :=
        (show Subsingleton (LocalizationAt θ V) from van).elim _ _
      obtain ⟨a,ha⟩ := LocalizedModule.mk_eq.mp eq
      rw [one_smul,one_smul,smul_zero] at ha
      let b : denominators φ := ⟨ι a.val,test a.val a.property⟩
      have kill : b • x = 0 := (same a.val x).trans ha
      rw [← LocalizedModule.zero_mk s]
      refine LocalizedModule.mk_eq.mpr ⟨b,?_⟩
      rw [smul_comm b s,kill,smul_zero,smul_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem bernstein_of_spectral {R : Type} [CommRing R]
    (D : SmoothCenter (G) k R) (θ : R →+* k) (φ : (Z) →+* k)
    (test : ∀ z, θ z ≠ 0 → φ (toBernstein D z) ≠ 0)
    (q : ℕ) (van : d.localizedZero q (specialize (fullLevel t I q) D (full_open q)) θ) :
    d.localizedZero q ((allLevels t I k).op q) φ := by
  let _ : Module R (B q) := Module.compHom (B q)
    (d.specializeLevel q (specialize (fullLevel t I q) D (full_open q)))
  let _ : Module (Z) (B q) := Module.compHom (B q) (d.specializeLevel q ((allLevels t I k).op q))
  exact enlarge_action θ φ (toBernstein D) test (fun _ _ => rfl) van

theorem separates_bernstein (van : d.bernsteinVanishing tk) : S.separatesDistinct := by
  intro m χ lc reg
  by_cases nt : Nontrivial (Principal.space (upper F I) diag χ)
  · apply (van m χ lc reg).mono
    intro q zero x V _ _ σ sm _ y A eq fix
    subst χ
    obtain ⟨a,_,ha⟩ := A.witness
    have ny : y ≠ 0 := fun e => ha (congrFun ((congrArg A.f e).trans (map_zero _)) a)
    apply d.separates_of_localization q σ fix ((allLevels t I k).op q) _ A x zero
    intro z nz
    have e := fixed_action (fullLevel t I q) (full_open q) (C) σ sm z fix
    rw [principal_embedded tk m reg sm (Principal.embeds sm A),
      coefficients,(allLevels t I k).recovers_op] at e
    exact ne_of_eq_of_ne e.symm (smul_ne_zero nz ny)
  apply Filter.Eventually.frequently
  filter_upwards with q
  intro x V _ _ σ sm _ y A eq _
  subst χ
  obtain ⟨a,_,ha⟩ := A.witness
  have ny : y ≠ 0 := fun e => ha (congrFun ((congrArg A.f e).trans (map_zero _)) a)
  obtain ⟨i,hi,_⟩ := Principal.embeds sm A
  exact (nt ⟨i y,i 0,hi.ne ny⟩).elim

attribute [local instance] TestComparison.ringZ

theorem bernstein_of_test [Nonempty I] (P : TestComparison t I k)
    (van : ∀ η : Torus F I →* kˣ, GenericRegular η →
      (∃ w ∈ weilWild t, torusParameter η w ≠ 1) →
      ∃ᶠ q in atTop, d.localizedZero q (specialize (fullLevel t I q) P.center (full_open q))
        (P.eval (toralImage η))) : d.bernsteinVanishing tk := by
  intro m χ lc reg nt
  let u := Units.mk0 (t:k) tk
  let ν : I → Fin 3 → kˣ := inverseHalf u
  let _ : (weilWild t).Normal := weil_normal
  let _ : CompactSpace (weilWild t) := weil_compact
  have gen : RamifiedGeneric (fun _ => weilWild t) ((splitParameter ν).characters χ) := by
    apply ramified_generic_of_distinct _ ((splitParameter ν).reciprocity m) lc reg
    intro i U
    obtain ⟨n,h⟩ := weil_powers U
    rw [Subgroup.index_eq_card] at h
    rw [h,Nat.cast_pow]
    exact pow_ne_zero _ tk
  apply (van _ (normalized_regular 1 ν χ lc gen) (normalized_ramified 1 ν χ gen)).mono
  intro q zero
  refine d.bernstein_of_spectral P.center _ _ ?_ q zero
  intro z nz bad
  obtain ⟨f,_,live⟩ := P.test χ m lc reg nt u rfl z nz
  apply live
  rw [← acts_via_bernstein,principal_scalar tk m reg,bad,zero_smul]
  rfl

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
