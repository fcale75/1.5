import ACSP.ToralCenter
import ACSP.FiniteCoefficientTest

/-! # From vanishing in the tower to separation at every level -/
namespace ACSP.Picard.Sim
open Filter Weil Generation LocalInertia CosetInduction Ball
noncomputable section
attribute [local instance] ToralCenter.ringZ
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {B : ℕ → Type} [∀ q, AddCommGroup (B q)] [∀ q, Module k (B q)]
    (P : ToralCenter t I k) (S : PullSystem t I k B)
local notation "G" => GroupAt ℚ_[t] I

def ToralCenter.vanishes : Prop :=
  letI : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  ∀ η : Torus ℚ_[t] I →* kˣ, GenericRegular η →
    (∃ w ∈ weilWild t, torusParameter η w ≠ 1) →
    Subsingleton (LocalizationAt (P.eval (toralImage η)) S.Limit)

theorem ToralCenter.kills (van : P.vanishes S) (η : Torus ℚ_[t] I →* kˣ)
    (gen : GenericRegular η) (wild : ∃ w ∈ weilWild t, torusParameter η w ≠ 1)
    (x : S.Limit) :
    ∃ z, P.eval (toralImage η) z ≠ 0 ∧ P.center.act S.rep S.smooth z x = 0 := by
  let _ : Module P.Z S.Limit := Module.compHom S.Limit (P.center.act S.rep S.smooth)
  have eq : LocalizedModule.mk x (1 : denominators (P.eval (toralImage η))) =
      LocalizedModule.mk (0 : S.Limit) 1 := (van η gen wild).elim _ _
  obtain ⟨z,h⟩ := LocalizedModule.mk_eq.mp eq
  rw [one_smul,one_smul,smul_zero] at h
  exact ⟨z.val,z.property,h⟩

variable [Nonempty I] [IsAlgClosed k]

theorem ToralCenter.separates (tk : (t:k) ≠ 0) (van : P.vanishes S)
    (q : ℕ) (x : B q) {V : Type} [AddCommGroup V] [Module k V]
    {σ : G →* V ≃ₗ[k] V} (sm : Smooth σ) (irr : ∀ W, Stable σ W → W ≠ ⊥ → W = ⊤)
    {y : V} (A : Induced σ (upper ℚ_[t] I) diag (K t I) y) (m : ℕ)
    (dist : DistinctOnUnits A.χ (direction (t := t) ℚ_[t] m))
    (fix : ∀ g ∈ fullLevel t I q, σ g y = y) : S.separates q x (A.f y) := by
  obtain ⟨η,gen,wild,support⟩ := P.support tk sm irr A m dist
  obtain ⟨z,nz,kill⟩ := P.kills S van η gen wild (S.inc q x)
  obtain ⟨c,nc,scalar⟩ := support z nz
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

theorem ToralCenter.distinct (tk : (t:k) ≠ 0) (van : P.vanishes S) : S.separatesDistinct := by
  intro m χ lc dist
  apply Filter.Eventually.frequently
  filter_upwards with q
  intro x V _ _ σ sm irr y A eq fix
  subst χ
  exact P.separates S tk van q x sm irr A m dist fix

end
end ACSP.Picard.Sim
