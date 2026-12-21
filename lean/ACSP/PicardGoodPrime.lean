import ACSP.PicardHeckeSupport
import ACSP.FixedToralVanishing

/-! # Applying the good-prime argument to the tower of surfaces -/
namespace ACSP.Picard.Sim
open Filter Weil Generation LocalInertia CosetInduction Ball
noncomputable section
attribute [local instance] ToralCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (P : ToralCenter t I k) (S : PullSystem t I k B)

variable (ℓ : ℕ) [Fact ℓ.Prime]

def ToralCenter.goodPrimes : Prop :=
  ∀ (χ : Torus ℚ_[t] I →* kˣ) (m : ℕ), IsLocallyConstant χ →
    DistinctOnUnits χ (direction (t := t) ℚ_[t] m) →
    ∀ μ ν, GoodComparison χ m (P.center.act S.rep S.smooth)
      (P.eval (toralImage (normalized μ ν χ))) ℓ

variable [IsAlgClosed k] [CharP k ℓ]

theorem ToralCenter.distinct_of_good (ne : ℓ ≠ t) (van : P.goodPrimes S ℓ) :
    S.separatesDistinct := by
  intro m χ lc dist
  apply Filter.Eventually.frequently
  filter_upwards with q
  intro x V _ _ σ sm irr y A eq fix
  subst χ
  obtain ⟨φ,scalar⟩ := A.central_character (data t I m).compact (data t I m).iw sm irr P.center
  obtain ⟨μ,ν,le⟩ := P.compare σ sm irr _ A m dist φ scalar
  obtain ⟨z,nz,kill⟩ := GoodComparison.kill _ _ _ _ ne dist (van _ m lc dist μ ν) (S.inc q x)
  have nc : φ z ≠ 0 := fun h => nz (le (RingHom.mem_ker.mpr h))
  have fixed : ∀ g ∈ fullLevel t I q, S.rep g (S.inc q x) = S.inc q x :=
    fun _ h => S.fixed h x
  rw [finite_formula (fullLevel t I q) (full_open q) P.center S.rep S.smooth z fixed
    (fun i => i.out) (fun i => QuotientGroup.out_eq' i),← Finset.sum_attach] at kill
  let w := coefficients (fullLevel t I q) P.center (full_open q) z
  obtain ⟨n,h,rel⟩ := (S.relation_iff x (fun i : w.support => i.val.out)
    (fun i => w i.val)).mp kill
  obtain ⟨g,_,hg⟩ := A.witness
  refine ⟨w.support,inferInstance,fun i => i.val.out,fun i => w i.val,n,h,rel,g,?_⟩
  have e := finite_formula (fullLevel t I q) (full_open q) P.center σ sm z fix
    (fun i => i.out) (fun i => QuotientGroup.out_eq' i)
  rw [scalar,← Finset.sum_attach] at e
  have p := congrArg A.f e
  rw [map_sum,map_smul] at p
  have r := congrFun p g
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A.equiv] at r
  exact ne_of_eq_of_ne r.symm (mul_ne_zero nc hg)

end
end ACSP.Picard.Sim

namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H


variable [Fintype I] [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

def sphericalLocalized (P : ToralCenter t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    P.goodPrimes (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) ((G) ⧸ U.toSubgroup) Y.D k) ℓ

theorem separated_of_spherical [IsAlgClosed k] [CharP k ℓ] {τ : I → E →+* ℚ_[t]}
    {Y : Domain (GU H)} (ne : ℓ ≠ t) (P : ToralCenter t I k)
    (h : sphericalLocalized t H ℓ P τ Y) : separated t H k τ Y := by
  obtain ⟨W,hW⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
  exact P.distinct_of_good _ ℓ ne (hW U le cp)

end
end ACSP.Picard.Sim.Away.Quadratic

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL

def FixedGoodPrimes (c : Fˣ) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    1 < Module.finrank ℂ (Variations d (Module.finBasis ℚ F)) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ (P : Sim.ToralCenter t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)))
      (Y : Sim.Domain (Sim.GU (diagonalForm a d))), Realizes d Y ∧
      Sim.Away.Quadratic.sphericalLocalized t (diagonalForm a d) ℓ P τ Y

variable {a σ} {c : Fˣ}

set_option maxHeartbeats 1900000 in
theorem FixedGoodPrimes.separation (van : FixedGoodPrimes a σ c)
    (hc : σ c.val < 0) (oc : ∀ ν : F →+* ℝ, ν ≠ σ → 0 < ν c.val) :
    FixedSeparation a c := by
  intro ha cm
  let d : Fin 3 → Fˣ := ![c,1,1]
  have neg : σ (d 0).val < 0 := hc
  have pos (i : Fin 3) (ne : i ≠ 0) : 0 < σ (d i).val := by
    fin_cases i
    · exact (ne rfl).elim
    · simp [d]
    · simp [d]
  have other (ν : F →+* ℝ) (n : ν ≠ σ) (i : Fin 3) : 0 < ν (d i).val := by
    fin_cases i <;> simp [d,oc ν n]
  have dim := variations_dimension d (Module.finBasis ℚ F) σ neg pos other
  intro ℓ hl
  obtain ⟨b,h⟩ := van ha cm neg pos other (diagonal_polarized ha d σ)
    (Sim.Geometric.pel_functor d) (Sim.Geometric.reduced_simple d a)
    (Sim.Geometric.simple_geometric d a) (by rw [dim]; decide) ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  have cov := EmbeddingPrime.quadratic hf τ ex
  obtain ⟨P,Y,hY,v⟩ := h t gt large ne st τ ex cov (Sim.Geometric.split_functor d st τ ex)
    (Sim.Geometric.selfDual_at_split d st τ ex) (Sim.Geometric.integral_model d st τ ex)
  exact ⟨Y,hY,Sim.Away.Quadratic.separated_of_spherical t _
    ℓ ne P v⟩

end
end ACSP.Picard
