import ACSP.UniformHecke
import ACSP.TowerScalarComparison
import ACSP.FiniteCoefficientTest

/-! # Localized vanishing in H¹ with no assumption on the size of H¹ -/
namespace ACSP.Picard.Sim.Ball
open Singular Filter CosetInduction
open scoped TensorProduct
noncomputable section
attribute [local instance] SpectralData.ringZ
variable {I k : Type} {t : ℕ} [Fact t.Prime] [Fintype I] [Field k]
    {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module k (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module k (B n)]
    {S : PullSystem t I k A} {T : PullSystem t I k B}
    (P : SpectralData t I k)

theorem FiniteComparison.vanishing (f : FiniteComparison S T) (v : P.vanishes T) :
    P.vanishes S := by
  let _ : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  let _ : Module P.Z T.Limit := Module.compHom T.Limit (P.center.act T.rep T.smooth)
  let u : S.Limit →ₗ[P.Z] T.Limit := {
    toFun := f.limitMap
    map_add' := map_add _
    map_smul' := P.center.natural _ _ S.smooth T.smooth f.limitMap f.limitMap_action }
  intro η gen wild
  exact localized_injection (P.eval (toralImage η)) u f.limit_injective (v η gen wild)

theorem pullback_denominator (v : P.vanishes S)
    (η : Torus ℚ_[t] I →* kˣ) (gen : GenericRegular η)
    (wild : ∃ w ∈ LocalInertia.weilWild t, torusParameter η w ≠ 1) (q : ℕ) (x : A q) :
    ∃ z, P.eval (toralImage η) z ≠ 0 ∧ PullSystem.Descent.killedByPullbacks S P q z x := by
  let _ : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  have eq : LocalizedModule.mk (S.inc q x) (1 : denominators (P.eval (toralImage η))) =
      LocalizedModule.mk (0 : S.Limit) 1 := (v η gen wild).elim _ _
  obtain ⟨z,h⟩ := LocalizedModule.mk_eq.mp eq
  rw [one_smul,one_smul,smul_zero] at h
  have e : P.center.act S.rep S.smooth z.val (S.inc q x) = 0 := h
  have fix : ∀ a ∈ fullLevel t I q, S.rep a (S.inc q x) = S.inc q x := fun _ ha => S.fixed ha _
  rw [finite_formula (fullLevel t I q) (full_open q) P.center S.rep S.smooth _ fix
    (fun j => j.out) (fun j => QuotientGroup.out_eq' j),← Finset.sum_attach] at e
  let c := coefficients (fullLevel t I q) P.center (full_open q) z.val
  exact ⟨z.val,z.property,(S.relation_iff x (fun i : c.support => i.val.out)
    (fun i => c i.val)).mp e⟩

namespace Copies
variable {Γ : Type} [Group Γ] {τ : Γ →* GroupAt ℚ_[t] I}
    {X D : Type} [MulAction Γ X] [TopologicalSpace D] [MulAction Γ D]
    (F : Type) [Field F] [Algebra F k]
local notation "U" => cohomology τ X D k
local notation "V" => PullSystem.extend k (cohomology τ X D F)

theorem extend_killed (q : ℕ) (z : P.Z) (x : H1 (Base τ X D q) F)
    (h : PullSystem.Descent.killedByPullbacks V P q z ((1 : k) ⊗ₜ[F] x)) :
    PullSystem.Descent.killedByPullbacks U P q z (extendClass k F _ x) := by
  obtain ⟨n,h,rel⟩ := h
  refine ⟨n,h,?_⟩
  have e := congrArg (extendTensor F k (Base τ X D n)) rel
  rw [map_sum,map_zero] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  congr 1
  change pullback (h i).proj k (extendClass k F _ x) = extendTensor F k _
    ((pullback (h i).proj F).baseChange k ((1 : k) ⊗ₜ[F] x))
  rw [LinearMap.baseChange_tmul,extend_tmul,one_smul,extend_pull]

theorem vanish_after_extension [Finite F] [Algebra.IsAlgebraic F k]
    (d : (cohomology τ X D k).Descent)
    (v : P.vanishes V) : P.vanishes U := by
  have : Countable k := countable_algebraic F k
  apply (d.finite_iff P).mp
  apply (d.hecke_iff P).mp
  intro η gen wild
  apply Filter.Eventually.frequently
  filter_upwards with q
  obtain ⟨z,nz,hz⟩ := uniform_hecke F d P q (P.eval (toralImage η)) (by
    intro u
    let x := (Singular.boundary (Base τ X D q) F).range.mkQ u
    obtain ⟨z,nz,h⟩ := pullback_denominator P v η gen wild q ((1 : k) ⊗ₜ[F] x)
    exact ⟨z,nz,(d.killed_iff P q z _).mp (extend_killed P F q z x h)⟩)
  exact fun x => ⟨z,nz,(d.killed_iff P q z x).mpr (hz x)⟩

end Copies
end
end ACSP.Picard.Sim.Ball
