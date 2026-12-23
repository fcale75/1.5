import ACSP.HurwitzSiteBasis

/-! # Reading off a basis and scalar multiples from point values -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]


def PowerSites (a : k) (x : ℕ → Space F) (b : ℕ → Y F k) (n d : ℕ) : Prop :=
  ∀ j < n, ∀ i < n*d, (b i).val (x j) = if i/d = j then a^(i%d) else 0

omit [Fintype F] [CharP k 2] in
theorem basis_from_sites {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (rank : finrank k (Y F k) = n) (a : k) (x : ℕ → Space F) (z : x 0 = 0)
    (b : ℕ → Y F k) (site : PowerSites a x b n d) :
    PowerBlocks a b n d ∧ ∃ c : Basis (Fin n) k (Y F k),
      c.coord ⟨0,hn⟩ = evaluation F k ∧ ∀ i, b (i.val*d) = c i := by
  have value (j : ℕ) (hj : j < n) (i : ℕ) (hi : i < d) (l : Fin n) :
      (b (j*d+i)).val (x l.val) = if j = l.val then a^i else 0 := by
    have le := Nat.mul_le_mul_right d hj
    rw [Nat.succ_mul] at le
    rw [site _ l.isLt _ (lt_of_lt_of_le (Nat.add_lt_add_left hi _) le),Nat.add_comm,
      Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt hi,zero_add,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hi]
  have base (j : ℕ) (hj : j < n) (l : Fin n) :
      (b (j*d)).val (x l.val) = if j = l.val then 1 else 0 := by
    simpa using value j hj 0 hd l
  obtain ⟨c,hc,ev⟩ := site_basis hn rank x (fun i => b (i.val*d))
    (fun i j => by simpa only [Fin.ext_iff] using base _ i.isLt j)
  refine ⟨?_,c,?_,fun i => (hc i).symm⟩
  · intro j hj i hi
    apply site_ext c x ev
    intro l
    rw [value j hj i hi l,Submodule.coe_smul_of_tower,Pi.smul_apply,base j hj l]
    split <;> simp
  rw [ev,show (⟨0,hn⟩ : Fin n).val = 0 from rfl,z]
  rfl

end
end ACSP.Hurwitz.FiniteModel
