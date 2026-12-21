import ACSP.PrimeCohomologyComparison

/-! # Transporting generic vanishing from geometric to singular cohomology -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {H R I : Type} [Group H] [TopologicalSpace H]
    [Group R] [TopologicalSpace R]
    {ℓ t : ℕ} [Fact ℓ.Prime] [Fact t.Prime]
local notation "G" => GroupAt ℚ_[t] I
attribute [local instance] BettiTower.top AdelicOrbit.top OrbitSpace.top


open scoped TensorProduct


variable {A : PrimeCohomology H ℓ} {T : BettiTower H} (u : ArtinComparison T A)
    [Fintype I] (e : H ≃ₜ* R × GroupAt ℚ_[t] I)
    (U : OpenSubgroup R) (cp : IsCompact (U : Set R))
    {k : Type} [Field k] [Algebra (ZMod ℓ) k]
local notation "P" q => LocalLevel.principal t I q
local notation "L" q => levelAt e U cp (LocalLevel.principal t I q)

def ArtinComparison.deep (law : T.functorial) (k : Type) [Field k] [Algebra (ZMod ℓ) k] (m : ℕ)
    (small : ∀ q, m ≤ q → (L q).group ≤ u.bound.toSubgroup) :
    CofinalComparison m (T.cohomology e U cp law k).restriction
      ((A.localTower e U cp).extend k).restriction where
  map q h := u.over k (small q h)
  inj q h := u.injective k (small q h)
  natural := by
    intro n q a h hn hq x
    let j : (P n).allows (P q) a := h
    exact u.over_pull k (permits_local e U cp j) (small n hn) (small q hq) x

def PrimeCohomology.vanishing (A : PrimeCohomology H ℓ)
    (e : H ≃ₜ* R × GroupAt ℚ_[t] I) (C : ParabolicCenter t I k) : Prop :=
  ∃ W : OpenSubgroup R, ∀ U : OpenSubgroup R, U ≤ W → ∀ cp : IsCompact (U : Set R),
    ((A.localTower e U cp).extend k).genericZero C

include u in
theorem ArtinComparison.betti_zero (law : T.functorial) (C : ParabolicCenter t I k)
    (v : A.vanishing e C) : T.towerVanishing law e C := by
  obtain ⟨W,van⟩ := v
  let N := OpenSubgroup.comap e.symm.toMulEquiv.toMonoidHom e.symm.continuous u.bound
  obtain ⟨B,deep⟩ := product_refinement N
  obtain ⟨m,hm⟩ := eventually_atTop.1 deep
  refine ⟨B ⊓ W,?_⟩
  intro V le cv
  have small (q : ℕ) (hq : m ≤ q) :
      (levelAt e V cv (P q)).group ≤ u.bound.toSubgroup := by
    intro x hx
    have h : e x ∈ B.toSubgroup.prod (fullLevel t I q) :=
      ⟨(le hx.1).1,hx.2⟩
    have z : e.symm (e x) ∈ u.bound := hm q hq h
    rwa [e.symm_apply_apply] at z
  exact (u.deep e V cv law k m small).genericZero C
    (van V (le_trans le inf_le_right) cv)

end
end ACSP.Picard.Sim.Ball.DoubleCosets

