import ACSP.DefiniteNorm

/-!
# An orthonormal basis of the positive complement

Given a distinguished vector e, suppose every nonzero vector
perpendicular to e can be rescaled to length one. Extend an
orthonormal list by finding a vector in the kernel of its pairings
and the pairing against e.
-/
namespace ACSP.Hermitian.Form
open Module
noncomputable section
variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module D V]
    [FiniteDimensional D V] {H : Form D V} {e : V}

def pairing (H : Form D V) (y : V) : V →ₗ[D] D where
  toFun x := H.h x y
  map_add' x z := H.add x z y
  map_smul' a x := H.mul a x y

theorem extra_vector (H : Form D V) (e : V) {m : ℕ} (b : Fin m → V)
    (dim : m+1 < finrank D V) :
    ∃ x : V, x ≠ 0 ∧ H.h x e = 0 ∧ ∀ i, H.h x (b i) = 0 := by
  let f := (H.pairing e).prod (LinearMap.pi fun i => H.pairing (b i))
  have lt : finrank D (D × (Fin m → D)) < finrank D V := by
    rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin,add_comm]
    exact dim
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) lt)
  have eq := LinearMap.mem_ker.mp hx
  exact ⟨x,nx,congrArg Prod.fst eq,fun i => congrFun (congrArg Prod.snd eq) i⟩

theorem unit_list (norm : ∀ x, x ≠ 0 → H.h x e = 0 → Represented (H.h x x))
    (m : ℕ) (dim : m < finrank D V) :
    ∃ b : Fin m → V, (∀ i, H.h (b i) e = 0) ∧ (∀ i, H.h (b i) (b i) = 1) ∧
      ∀ i j, i ≠ j → H.h (b i) (b j) = 0 := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨b,eb,diag,off⟩ := ih (by omega)
    obtain ⟨x,nx,ex,bx⟩ := H.extra_vector e b dim
    obtain ⟨a,ha⟩ := norm x nx ex
    refine ⟨Fin.cons (a • x) b,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero,H.mul,ex,mul_zero]
      | succ i => rw [Fin.cons_succ,eb]
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero,H.mul_right,H.mul,ha]
      | succ i => rw [Fin.cons_succ,diag]
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (h rfl)
    · rw [Fin.cons_zero,Fin.cons_succ,H.mul,bx,mul_zero]
    · rw [Fin.cons_zero,Fin.cons_succ,H.symm,H.mul,bx,mul_zero,star_zero]
    · rw [Fin.cons_succ,Fin.cons_succ]
      exact off _ _ (fun r => h (congrArg Fin.succ r))

theorem orthogonal_list (norm : ∀ x, x ≠ 0 → H.h x e = 0 → Represented (H.h x x))
    {m : ℕ} (dim : m+1 = finrank D V) :
    ∃ b : Fin (m+1) → V, b 0 = e ∧ (∀ i, i ≠ 0 → H.h (b i) (b i) = 1) ∧
      ∀ i j, i ≠ j → H.h (b i) (b j) = 0 := by
  obtain ⟨b,eb,diag,off⟩ := unit_list norm m (by omega)
  refine ⟨Fin.cons e b,Fin.cons_zero _ _,?_,?_⟩
  · intro i hi
    cases i using Fin.cases with
    | zero => exact False.elim (hi rfl)
    | succ i => rw [Fin.cons_succ,diag]
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact False.elim (h rfl)
  · rw [Fin.cons_zero,Fin.cons_succ,H.symm,eb,star_zero]
  · rw [Fin.cons_zero,Fin.cons_succ,eb]
  · rw [Fin.cons_succ,Fin.cons_succ]
    exact off _ _ (fun r => h (congrArg Fin.succ r))

end
end ACSP.Hermitian.Form
