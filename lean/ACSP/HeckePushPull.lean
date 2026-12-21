import ACSP.HeckeTraceLaws

/-! # Geometric push-pull equals the convolution operator

Pull to a common principal refinement and trace back. Each coset
contributes the degree from the refinement to the intermediate
cover. The total multiplicity is the degree of the refinement. -/
namespace ACSP.Picard.Sim.Ball
open CosetInduction Filter
noncomputable section
variable {I k : Type} [Field k] {t : ℕ} [Fact t.Prime] [Fintype I]
    {q n : ℕ} {g : GroupAt ℚ_[t] I}
local notation "G" => GroupAt ℚ_[t] I
local notation "K" q => fullLevel t I q
local notation "P" q => LocalLevel.principal t I q
open PullSystem.Descent LocalLevel
local notation "L" q:max g:max => LocalLevel.intersection q g
local notation "dc" q:max g:max => DoubleCoset.mk (fullLevel t I q) (fullLevel t I q) g
variable {A : LocalLevel t I → Type} [∀ U, AddCommGroup (A U)] [∀ U, Module k (A U)]
    {T : LocalTower t I k A}

namespace LevelTrace
variable (tr : LevelTrace T) (d : T.restriction.Descent)

theorem support_class (q : ℕ) (g : G)
    (i : (doubleOperator (k := k) q (dc q g)).weights.support) :
    (dc q g) = (dc q i.val.out) := by
  have eq := (double_support (k := k) q (dc q g) i.val).mp i.property
  change _ = HeckeFunction.classOf (K q) (QuotientGroup.mk i.val.out)
  rw [QuotientGroup.out_eq',eq]

theorem push_pull (tk : (t:k) ≠ 0) (q : ℕ) (g : G) (x : A (P q)) :
    d.convolutionAction q (doubleOperator q (dc q g)) x = tr.correspondence q g x := by
  obtain ⟨n,⟨e,i,h⟩,hg⟩ := ((d.pull_double q (dc q g)).and (Admits.deep q g)).exists
  let y := d.convolutionAction q (doubleOperator q (dc q g)) x
  let z := tr.correspondence q g x
  have mult : (K n).relIndex (K q) • y = (K n).relIndex (K q) • z := by
    calc
      _ = tr.push (LocalLevel.mono e) (T.restriction.res q n e y) :=
        (tr.degree (LocalLevel.mono e) y).symm
      _ = ∑ _j : (doubleOperator (k := k) q (dc q g)).weights.support,
          (K n).relIndex (L q g).group • z := by
        unfold y
        rw [h x,map_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact (tr.coset_trace e hg (i j) (support_class q g j) x).trans (tr.deep_trace e hg x)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,intersection_degree,smul_smul,mul_comm,
          Subgroup.relIndex_mul_relIndex (K n) (L q g).group (K q)
            (show (K n) ≤ (L q g).group from below_intersection e hg)
            (show (L q g).group ≤ (K q) from left_leg q g)]
  have nz : ((K n).relIndex (K q) : k) ≠ 0 := relative_index tk q n
  apply smul_right_injective _ nz
  dsimp only
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  exact mult

end LevelTrace
end
end ACSP.Picard.Sim.Ball
