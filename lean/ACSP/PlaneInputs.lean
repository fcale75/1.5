import ACSP.PlaneFactors

/-!
# Remaining local model and definite quotient inputs

Use the coefficient field and auxiliary character chosen in the proof.
For the one-variable restriction the only allowed copy of SL₂ is the
one acting on pair 2. The definite quotient data concern principal
units at the specified odd place.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp Picard
noncomputable section

variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : PlaneFactors r d v G T}

abbrev Coeff (ℓ : ℕ) [Fact ℓ.Prime] := AlgebraicClosure (ZMod ℓ)

structure LocalModels (ℓ : ℕ) [Fact ℓ.Prime] (params : Parameters (Coeff ℓ) t) where
  E : Type
  L : Type
  Q : Type
  W : Type
  Y : Type
  [ge : Group E]
  [gl : Group L]
  [te : TopologicalSpace E]
  [tl : TopologicalSpace L]
  [ie : IsTopologicalGroup E]
  [gw : AddCommGroup W]
  [mw : Module (Coeff ℓ) W]
  [gy : AddCommGroup Y]
  [my : Module (Coeff ℓ) Y]
  force : ∀ {X : Type} [AddCommGroup X] [Module (Coeff ℓ) X]
    (ρ : GroupSp (Fin 3) ℚ_[t] →* X ≃ₗ[Coeff ℓ] X),
    SmallRank params.D ρ → (∀ x, (∀ g, ρ g x = x) → x = 0) → ∀ x : X, x ≠ 0 → ℓ = 2
  U : ℓ = 2 → ∀ c : params.c, SliceModel params.ψ 0 1 c.val E L Q W
  origin : ∀ h c, (U h c).AtOrigin
  weil : ℓ = 2 → ∀ a : SpecialLinearGroup (Fin 2) ℚ_[t] →* GroupSp (Fin 3) ℚ_[t],
    ActsOnPair 2 a → PlaneModels params.ψ (fun c : params.c => c.val) a Y (ℚ_[t] × ℚ_[t])

attribute [instance] LocalModels.ge LocalModels.gl LocalModels.te LocalModels.tl LocalModels.ie
  LocalModels.gw LocalModels.mw LocalModels.gy LocalModels.my

variable {params : Parameters (Coeff ℓ) t} (M : LocalModels ℓ params)

structure DefiniteInput (f : PlaneFactors r d v G T) (M : LocalModels ℓ params) where
  H : Type
  N : Type
  [gh : Group H]
  [th : TopologicalSpace H]
  [ih : IsTopologicalGroup H]
  [gn : CommGroup N]
  Δ : Subgroup T
  ν : H →* N
  Γ : Subgroup H
  e : T →* H
  ap : ∀ j, ClassSet.Approximation e (f.i j) Δ Γ
  data : ∀ (h : ℓ = 2) j c (u : unitary A), u ≠ 1 → ‖u.val - 1‖ ≤ ‖(r.p:A)‖ →
    Definite ℚ_[t] ν Γ Δ e (f.i j) (f.idiv u) ((M.weil h _ ((v j).axis_pair d)).Ω c)

attribute [instance] DefiniteInput.gh DefiniteInput.th DefiniteInput.ih DefiniteInput.gn

namespace PlaneFactors
variable (f) (a : DefiniteInput f M)

def plane (ne : ℓ ≠ t) (u : unitary A) (nu : u ≠ 1) (small : ‖u.val - 1‖ ≤ ‖(r.p:A)‖)
    [IsUltrametricDist A] [NormedStarGroup A] [CharZero A] :
    PlaneData.{0} ℓ (Coeff ℓ) G ℚ_[t] (F →ₐ[ℚ] ℚ_[t]) params.c M.E M.L M.Q M.W M.Y
      (ℚ_[t] × ℚ_[t]) (SpecialLinearGroup (Fin 2) ℚ_[t]) (r.group d) T a.H a.N where
  J := f.J
  t := t
  ht := padic_nz t
  tk := CharP.cast_ne_zero_of_ne_of_prime (Coeff ℓ) (Fact.out : t.Prime) ne
  lim := padic_lim t
  ψ := params.ψ
  D := params.D
  c j := j.val
  nz j := params.nz _ j.property
  reps := params.cover
  force := M.force
  U := M.U
  origin := M.origin
  τ := f.τ
  σ := f.div.incl
  i := f.i
  a j := (v j).axisSL d
  first := f.first
  u := f.idiv u
  principal := principal_of_small _ f.cr r.odd (Nat.cast_ne_zero.mpr r.prime.ne_zero)
    r.decay u small
  r₀ := r.line d u
  nc := r.model.axis_noncentral _ (j := 0) (by decide) nu
  agree := f.eqR u
  comm := f.comm u
  apart := f.apart u
  B h j := M.weil h _ ((v j).axis_pair d)
  Δ := a.Δ
  ν := a.ν
  Γ := a.Γ
  e := a.e
  ap := a.ap
  data h j c := a.data h j c u nu small

end PlaneFactors
end
end ACSP.OddDivision
