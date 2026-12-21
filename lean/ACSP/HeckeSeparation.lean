import ACSP.HeckeSpecialization
import ACSP.FiniteCoefficientTest

/-! # A single Hecke operator detecting the principal-series vector

The operator may depend on the level, the class and the vector.
It need not be central. Its effect on the vector need only be nonzero.
-/
namespace ACSP.Picard.Sim.Ball.PullSystem.Descent
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    {S : PullSystem t I k B} (d : S.Descent) (q : ℕ)
local notation "G" => GroupAt ℚ_[t] I
local notation "L" => fullLevel t I q
local notation "M" => ((G) ⧸ L) →₀ k
local notation "H" => hecke (L) k
local notation "δ" => origin t I k q
variable {X : Type} [AddCommGroup X] [Module k X]
    (σ : GroupAt ℚ_[t] I →* X ≃ₗ[k] X) {y : X}
    (fix : ∀ g ∈ fullLevel t I q, σ g y = y)

omit [Fintype I] in
theorem finite_evaluation (w : M) :
    evaluate σ fix w = ∑ i : w.support, w i.val • σ i.val.out y := by
  rw [evaluate,Finsupp.linearCombination_apply,Finsupp.sum,← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  have e : orbit σ fix i.val = σ i.val.out y :=
    congrArg (orbit σ fix) (QuotientGroup.out_eq' i.val).symm
  rw [e]

theorem separates_of_operator
    (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (x : B q)
    (u : H) (kill : d.heckeOp q u x = 0)
    (detect : evaluate σ fix (u.val (δ)) ≠ 0) :
    S.separates q x (A.f y) := by
  let w := u.val (δ)
  have hx : ∀ g ∈ fullLevel t I q, S.rep g (S.inc q x) = S.inc q x :=
    fun _ hg => S.fixed hg x
  have zero : evaluate S.rep hx w = 0 := by
    change orbitMap S q x (u.val (δ)) = 0
    rw [← d.apply_operate]
    exact (congrArg (S.inc q) kill).trans (map_zero _)
  rw [finite_evaluation q S.rep hx w] at zero
  obtain ⟨n,h,rel⟩ := (S.relation_iff x (fun j : w.support => j.val.out)
    (fun j => w j.val)).mp zero
  refine ⟨w.support,inferInstance,fun j => j.val.out,fun j => w j.val,n,h,rel,?_⟩
  by_contra! van
  apply detect
  apply A.inj
  rw [finite_evaluation q σ fix,map_sum,map_zero]
  funext g
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A.equiv,Pi.zero_apply] using van g

variable {Z : Type} [CommRing Z] (u : Z →+* hecke (fullLevel t I q) k) (θ : Z →+* k)

def localizedZero (d : S.Descent) (q : ℕ)
    (u : Z →+* hecke (fullLevel t I q) k) (θ : Z →+* k) : Prop :=
  letI : Module Z (B q) := Module.compHom (B q) (d.specializeLevel q u)
  Subsingleton (LocalizationAt θ (B q))

theorem separates_of_localization
    (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (x : B q)
    (zero : d.localizedZero q u θ)
    (detect : ∀ z, θ z ≠ 0 → evaluate σ fix ((u z).val (δ)) ≠ 0) :
    S.separates q x (A.f y) := by
  let _ : Module Z (B q) := Module.compHom (B q) (d.specializeLevel q u)
  have eq : LocalizedModule.mk x (1 : denominators θ) = LocalizedModule.mk (0 : B q) 1 :=
    (show Subsingleton (LocalizationAt θ (B q)) from zero).elim _ _
  obtain ⟨z,h⟩ := LocalizedModule.mk_eq.mp eq
  rw [one_smul,one_smul,smul_zero] at h
  exact d.separates_of_operator q σ fix A x (u z.val) h (detect z.val z.property)

end
end ACSP.Picard.Sim.Ball.PullSystem.Descent
