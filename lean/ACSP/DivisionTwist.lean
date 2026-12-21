import ACSP.DivisionRadius
import ACSP.WildCancellation

/-! # One local depth test for each scalar restriction to wild inertia -/
namespace ACSP.FiniteIdeles.WildReciprocity
open NumberField IsDedekindDomain Matrix ClassSet Weil
noncomputable section
variable {F : Type} [Field F] [NumberField F] {R : Reciprocity F}
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
    {D Y : Type} [NormedDivisionRing D] [AddCommGroup Y] [Module (PadicAlgCl 2) Y]
local notation "K" => PadicAlgCl 2
local notation "Z" => (v.adicCompletion F)ˣ
variable {u : WildReciprocity R v} {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {π : Dˣ →* Y ≃ₗ[PadicAlgCl 2] Y} {W : Submodule (PadicAlgCl 2) Y}
    {ν : Dˣ →* (v.adicCompletion F)ˣ}

/-- Only scalar wild inertia needs a test, and one character suffices. -/
def OneTwist (u : WildReciprocity R v) (ρ : Galois F →* GL (Fin 2) K)
    (π : Dˣ →* Y ≃ₗ[K] Y) (W : Submodule K Y) (ν : Dˣ →* Z) : Prop :=
  Scalar R v ρ → ∃ χ : Z →* Kˣ, IsLocallyConstant χ ∧ u.Cancels ρ χ ∧
    DivisionDepthZero π W (χ.comp ν)

/-- The exponent is fixed by the order of the image of wild inertia.
The assertion about depth can be checked for any smooth extension of
the determinant. -/
theorem oneTwist_of_determinant (prime : p.Prime) (odd : Odd p)
    (over : (p : 𝓞 F) ∈ v.asIdeal) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (test : Scalar R v ρ → ∀ δ : Z →* Kˣ, IsLocallyConstant δ →
      (∀ g : R.wild v, (ρ g.val).val.det = (δ (u.units g)).val) →
      DivisionDepthZero π W ((δ ^ (Nat.card (ρ.comp (R.wild v).subtype).range / 2)).comp ν)) :
    OneTwist u ρ π W ν := by
  intro sc
  obtain ⟨δ,lc,det,n,ord,kills⟩ := u.exists_cancel prime odd over ct sc
  refine ⟨δ^n,lc.comp (fun x => x^n),kills,?_⟩
  have e : Nat.card (ρ.comp (R.wild v).subtype).range / 2 = n := by omega
  simpa only [e] using test sc δ lc det

theorem OneTwist.fixed [IsUltrametricDist D] (h : OneTwist u ρ π W ν)
    (prime : p.Prime) (over : (p : 𝓞 F) ∈ v.asIdeal) (small : ‖(p:D)‖ < 1)
    (ct : Continuous ν) (stable : Stable π W) (irr : ∀ U ≤ W, Stable π U → U ≠ ⊥ → U = W)
    {χ : Z →* Kˣ} (kill : u.Cancels ρ χ) {y : Y} (hy : y ∈ W)
    {d : Dˣ} (hd : d ∈ principalUnits D) : (χ (ν d)).val • π d y = y := by
  obtain ⟨ψ,_,cancels,depth⟩ := h kill.scalar
  rw [kill.agree cancels prime over small ν ct hd]
  exact depth.fixed stable irr hy hd

/-- With scalar wild inertia one can test exactly one specified character.
Neither the extension of the determinant away from principal units nor
the choice of a cancelling character affects the answer. -/
theorem oneTwist_iff [IsUltrametricDist D] (prime : p.Prime) (odd : Odd p)
    (over : (p : 𝓞 F) ∈ v.asIdeal) (small : ‖(p:D)‖ < 1) (cn : Continuous ν)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (stable : Stable π W) (irr : ∀ U ≤ W, Stable π U → U ≠ ⊥ → U = W) (ne : W ≠ ⊥)
    (sc : Scalar R v ρ) (δ : Z →* Kˣ) (lc : IsLocallyConstant δ)
    (det : ∀ g : R.wild v, (ρ g.val).val.det = (δ (u.units g)).val) :
    OneTwist u ρ π W ν ↔
      DivisionDepthZero π W ((δ ^ (Nat.card (ρ.comp (R.wild v).subtype).range / 2)).comp ν) := by
  obtain ⟨δ₀,_,det₀,n,ord,kills⟩ := u.exists_cancel prime odd over ct sc
  rw [show Nat.card (ρ.comp (R.wild v).subtype).range / 2 = n by omega]
  have kill : u.Cancels ρ (δ^n) := by
    intro g
    have e : δ (u.units g) = δ₀ (u.units g) := Units.ext ((det g).symm.trans (det₀ g))
    rw [MonoidHom.pow_apply,e,← MonoidHom.pow_apply]
    exact kills g
  constructor
  · intro h a _ lt
    obtain ⟨y,hy,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    exact ⟨y,hy,nz,fun d hd => h.fixed prime over small cn stable irr kill hy (hd.trans lt)⟩
  exact fun dep _ => ⟨δ^n,lc.comp (fun x => x^n),kill,dep⟩

/-- Local and global compatibility need only give equality of traces on
wild inertia. Depth preservation is used only for tame twists of the
local parameter, and only in the direction from the parameter to π. -/
theorem oneTwist_of_local_parameter (prime : p.Prime) (odd : Odd p)
    (over : (p : 𝓞 F) ∈ v.asIdeal) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (σ : R.wild v →* GL (Fin 2) K) (cs : ∀ i j, Continuous (fun g => (σ g).val i j))
    (trace : ∀ g, (σ g).val.trace = (ρ g.val).val.trace)
    (depth : ∀ χ : Z →* Kˣ, IsLocallyConstant χ →
      (∀ g, (χ (u.units g)).val • (σ g).val = 1) → DivisionDepthZero π W (χ.comp ν)) :
    OneTwist u ρ π W ν := by
  intro sc
  obtain ⟨δ,lc,det,n,_,kills⟩ := u.exists_cancel prime odd over ct sc
  have : CompactSpace (R.wild v) := isCompact_iff_compactSpace.mp (R.closed v).isCompact
  have fin : Finite σ.range := by
    refine Hecke.wild_finite ?_ σ cs
    intro H
    obtain ⟨b,e⟩ := R.powers v p prime over H
    rw [e]
    exact odd.pow
  let τ := ρ.comp (R.wild v).subtype
  have kill (g : R.wild v) :
      GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (τ g)^n) * τ g = 1 := by
    apply Units.ext
    rw [Units.val_mul,GeneralLinearGroup.coe_scalar,Units.val_pow_eq_pow_val,
      GeneralLinearGroup.val_det_apply,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
      Matrix.smul_mul,one_mul,Units.val_one]
    have e := kills g
    rw [MonoidHom.pow_apply,Units.val_pow_eq_pow_val,← det] at e
    exact e
  have sm : IsLocallyConstant (δ ^ n : Z →* Kˣ) := lc.comp (fun x => x^n)
  refine ⟨δ^n,sm,kills,depth _ sm (fun g => ?_)⟩
  have e := Hecke.Wild.twist_trivial (RingHom.id K) σ τ fin trace n kill g
  have same := Hecke.Wild.same_det (RingHom.id K) (A := (σ g).val) (B := (τ g).val)
    (trace g) (by
      have t := trace (g^2)
      rw [map_pow,Subgroup.coe_pow,map_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val] at t
      exact t)
  rw [MonoidHom.pow_apply,Units.val_pow_eq_pow_val,← det]
  rw [same] at e
  exact e

end
end ACSP.FiniteIdeles.WildReciprocity
