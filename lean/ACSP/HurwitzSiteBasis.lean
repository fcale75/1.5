import ACSP.HurwitzDigitDegree

/-! # Evaluations as coordinates on the even functions

For the prescribed number of sign orbits, it suffices to know
the values at the chosen representatives. This identifies all the
binary columns, even if initially specified only at those sites.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


def evaluateAt (x : Space F) : Y F k →ₗ[k] k :=
  (LinearMap.proj x).comp (Y F k).subtype

omit [CharP k 2] [Fintype F] in
theorem site_basis {n : ℕ} (hn : 0 < n) (rank : finrank k (Y F k) = n)
    (x : ℕ → Space F) (v : Fin n → Y F k)
    (site : ∀ i j : Fin n, (v i).val (x j.val) = if i = j then 1 else 0) :
    ∃ c : Basis (Fin n) k (Y F k), (∀ i, c i = v i) ∧
      (∀ j, c.coord j = evaluateAt (x j.val)) := by
  have lin : LinearIndependent k v := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf j
    have e := congrArg (evaluateAt (k := k) (x j.val)) hf
    rw [map_sum,map_zero] at e
    have ev (i : Fin n) : evaluateAt (x j.val) (v i) = if i = j then 1 else 0 := site i j
    simpa only [map_smul,ev,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] using e
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have card := (Fintype.card_fin n).trans rank.symm
  let c := basisOfLinearIndependentOfCardEqFinrank lin card
  have eq : ∀ i, c i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank lin card)
  refine ⟨c,eq,?_⟩
  intro j
  apply c.ext
  intro i
  rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,eq]
  exact (site i j).symm

omit [CharP k 2] [Fintype F] in
theorem site_ext {n : ℕ} (c : Basis (Fin n) k (Y F k)) (x : ℕ → Space F)
    (ev : ∀ j, c.coord j = evaluateAt (x j.val))
    (u v : Y F k) (h : ∀ j : Fin n, u.val (x j.val) = v.val (x j.val)) : u = v := by
  apply c.repr.injective
  ext j
  rw [← Basis.coord_apply,← Basis.coord_apply,ev]
  exact h j

end
end ACSP.Hurwitz.FiniteModel
