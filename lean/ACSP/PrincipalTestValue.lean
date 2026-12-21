import ACSP.RegularPrincipalScalar
import ACSP.ToralCenter
import ACSP.ModulusThree

/-! # A single value for the local comparison at a split prime

For a regular inducing character choose any vector with value one
at the identity. The value there after applying a central operator
determines its action in every representation embedded in the induction.
-/
namespace ACSP.Picard.Sim
open Principal LocalInertia
noncomputable section

variable {t : ℕ} [Fact t.Prime] {I k Z : Type} [Fintype I] [Field k] [CommRing Z]
    {χ : Torus ℚ_[t] I →* kˣ} (tk : (t:k) ≠ 0) (m : ℕ)
    (dist : DistinctOnUnits χ (direction (t := t) ℚ_[t] m))
    (C : SmoothCenter (GroupAt ℚ_[t] I) k Z)
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I
local notation "V" => space (upper ℚ_[t] I) diag χ
local notation "A" => series (upper ℚ_[t] I) diag χ
local notation "sm" => smooth (upper ℚ_[t] I) diag χ

omit [Fintype I] in
theorem normalized_test [Nontrivial (V)] : ∃ f : V, f.val 1 = 1 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have h : ∃ g, v.val g ≠ 0 := by
    by_contra! z
    exact hv (Subtype.ext (funext z))
  obtain ⟨g,hg⟩ := h
  refine ⟨(v.val g)⁻¹ • (A) g v,?_⟩
  change (v.val g)⁻¹ * v.val (1*g) = 1
  rw [one_mul,inv_mul_cancel₀ hg]

include tk dist in
theorem central_value (f : V) (one : f.val 1 = 1) (z : Z) (v : V) :
    C.act (A) (sm) z v = (C.act (A) (sm) z f).val 1 • v := by
  obtain ⟨r,hr⟩ := Pivot.regular_scalar tk m dist (C.act (A) (sm) z)
    (C.commutes (A) (sm) z)
  have val : (C.act (A) (sm) z f).val 1 = r := by
    rw [hr]
    change r * f.val 1 = r
    rw [one,mul_one]
  rw [val,hr]

include tk dist in
theorem embedded_value {X : Type} [AddCommGroup X] [Module k X]
    {σ : G →* X ≃ₗ[k] X} (s : Smooth σ) (h : Embeds (upper F I) diag χ σ)
    (f : V) (one : f.val 1 = 1) (z : Z) (v : X) :
    C.act σ s z v = (C.act (A) (sm) z f).val 1 • v := by
  obtain ⟨i,hi,eq⟩ := h
  apply hi
  rw [C.natural σ (A) s (sm) i eq,central_value tk m dist C f one,map_smul]

structure TestComparison (t : ℕ) [Fact t.Prime] (I k : Type) [Fintype I] [Field k] where
  Z : Type
  [ringZ : CommRing Z]
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  eval : (weil t →* GroupAt k I) → Z →+* k
  test : ∀ (ξ : Torus ℚ_[t] I →* kˣ) (n : ℕ), IsLocallyConstant ξ →
    DistinctOnUnits ξ (direction (t := t) ℚ_[t] n) →
    Nontrivial (space (upper ℚ_[t] I) diag ξ) →
    ∀ q : kˣ, q.val = (t:k) → ∀ z : Z,
      eval (toralImage (normalized 1 (inverseHalf q) ξ)) z ≠ 0 →
      ∃ f : space (upper ℚ_[t] I) diag ξ, f.val 1 = 1 ∧
        (center.act (series (upper ℚ_[t] I) diag ξ) (smooth _ _ _) z f).val 1 ≠ 0

attribute [local instance] TestComparison.ringZ

def TestComparison.toral (P : TestComparison t I k) (nt : (t:k) ≠ 0) :
    ToralCenter t I k where
  Z := P.Z
  center := P.center
  eval := P.eval
  compare := by
    intro X _ _ σ s _ y B n reg φ scalar
    let q := Units.mk0 (t:k) nt
    refine ⟨1,inverseHalf q,fun z hz => ?_⟩
    apply RingHom.mem_ker.mpr
    by_contra nz
    obtain ⟨g,_,ng⟩ := B.witness
    have ny : y ≠ 0 := fun e => ng (congrFun ((congrArg B.f e).trans (map_zero _)) g)
    have ntV : Nontrivial (space (upper F I) diag B.χ) := by
      obtain ⟨i,inj,_⟩ := embeds s B
      exact ⟨i y,i 0,inj.ne ny⟩
    obtain ⟨f,one,live⟩ := P.test B.χ n B.lc reg ntV q rfl z nz
    have eq := (embedded_value nt n reg P.center s (embeds s B) f one z y).symm.trans (scalar z y)
    exact live ((smul_left_injective k ny eq).trans (RingHom.mem_ker.mp hz))

end
end ACSP.Picard.Sim
