import ACSP.HurwitzLargeRank

/-! # Uniqueness of the two upper right entries

The two extreme quotients have the same character. Thus a change
of an upper right entry multiplies the generator by a commuting
operator 1 + aN with N² = 0. The parameters add along words.
Checking the relations on one vector outside the kernel of N
makes the parameters descend to an additive character of H.
-/
namespace ACSP.Hurwitz.Corner
open Words Machine Presentation
noncomputable section

variable {k : Type} [Field k] {W : Rep.{0} k H}
    (N : W →ₗ[k] W) (nil : ∀ x, N (N x) = 0)
    (comm : ∀ g x, N (W.ρ g x) = W.ρ g (N x))

def change (g : H × Multiplicative k) : W →ₗ[k] W :=
  (W.ρ g.1).comp (LinearMap.id + g.2.toAdd • N)

theorem change_apply (g : H × Multiplicative k) (x : W) :
    change N g x = W.ρ g.1 (x + g.2.toAdd • N x) := rfl

theorem change_one (x : W) : change N 1 x = x := by simp [change_apply]

include nil comm in
theorem change_mul (g h : H × Multiplicative k) (x : W) :
    change N (g*h) x = change N g (change N h x) := by
  simp only [change_apply,Prod.fst_mul,Prod.snd_mul,toAdd_mul,map_mul,Module.End.mul_apply,
    comm,map_add,map_smul,nil,map_zero,smul_zero,add_zero,add_smul]
  abel

def permutation : H × Multiplicative k →* Equiv.Perm W where
  toFun g := {
    toFun := change N g
    invFun := change N g⁻¹
    left_inv := fun x => by rw [← change_mul N nil comm,inv_mul_cancel,change_one]
    right_inv := fun x => by rw [← change_mul N nil comm,mul_inv_cancel,change_one] }
  map_one' := Equiv.ext (change_one N)
  map_mul' g h := Equiv.ext (change_mul N nil comm g h)

def wordPair (a : Gen → k) : FreeGroup Gen →* H × Multiplicative k :=
  (PresentedGroup.mk rels).prod (FreeGroup.lift (fun i => Multiplicative.ofAdd (a i)))

theorem pair_letter (a : Gen → k) (i : Gen) :
    wordPair a (FreeGroup.of i) = (PresentedGroup.of i,Multiplicative.ofAdd (a i)) := by
  simp only [wordPair,MonoidHom.prod_apply,FreeGroup.lift_apply_of]
  rfl

theorem forced [CharP k 2] (a : Gen → k) (x : W) (nz : N x ≠ 0)
    (test : ∀ p ∈ relations
      (permutation N nil comm (A,Multiplicative.ofAdd (a false)))
      (permutation N nil comm (B,Multiplicative.ofAdd (a true))), p x = x) :
    ∀ i, a i = 0 := by
  let f := (permutation N nil comm).comp (wordPair a)
  let u (i : Gen) := Multiplicative.ofAdd (a i)
  have rel : ∀ r ∈ rels, FreeGroup.lift u r = 1 := by
    intro r hr
    have m : f r ∈ relations (f (FreeGroup.of false)) (f (FreeGroup.of true)) := by
      rw [← map_relations]
      exact List.mem_map_of_mem hr
    simp only [f,MonoidHom.comp_apply,pair_letter] at m
    have e := test _ m
    change W.ρ (PresentedGroup.mk rels r) (x + (FreeGroup.lift u r).toAdd • N x) = x at e
    rw [PresentedGroup.one_of_mem hr,map_one,Module.End.one_apply] at e
    have z := (smul_eq_zero.mp (add_left_cancel (e.trans (add_zero x).symm))).resolve_right nz
    exact Multiplicative.toAdd.injective z
  let φ : H →* Multiplicative k := PresentedGroup.toGroup rel
  have ha (i : Gen) : φ (PresentedGroup.of i) = u i := PresentedGroup.toGroup.of rel
  obtain ⟨ab,cube⟩ := abelian_values φ
  rw [A,B,ha,ha] at ab
  rw [B,ha,show 3 = 2+1 by rfl,pow_succ,sq] at cube
  have two : u true * u true = 1 := Multiplicative.toAdd.injective (CharTwo.add_self_eq_zero _)
  rw [two,one_mul] at cube
  intro i
  cases i
  · exact congrArg Multiplicative.toAdd (ab.trans cube)
  exact congrArg Multiplicative.toAdd cube

end
end ACSP.Hurwitz.Corner
