import ACSP.HerbrandOrbits

/-! # Norm-one vectors in a permutation module are differences -/
namespace ACSP.Herbrand
noncomputable section
open Finset
open scoped Classical
local notation "Z" => Multiplicative ℤ
variable {X Y : Type} [Fintype X] [Fintype Y]
    {q : X → Y} {s : Equiv.Perm X} {e : Y → ℕ}

def single (a : X) : Z →* (X → Z) := MonoidHom.mulSingle (fun _ => Z) a

omit [Fintype X] in
theorem single_apply (a : X) (t : Z) (b : X) : single a t b = if b = a then t else 1 :=
  Pi.mulSingle_apply a t b

theorem expand (u : X → Z) : ∏ a, single a (u a) = u := by
  funext b
  simp [Finset.prod_apply,single_apply]

omit [Fintype X] [Fintype Y] in
theorem identify {A : Type*} [CommGroup A] (o : Orbits q s) (f : (X → Z) →* A)
    (kill : ∀ u, f (permDiff s u) = 1) (t : Z) {a b : X} (h : q a = q b) :
    f (single b t) = f (single a t) := by
  apply along o (fun x => f (single x t)) _ h
  intro x
  have eq : permDiff s (single (s x) t) = single (s x) t / single x t := by
    funext y
    change single (s x) t y / single (s x) t (s y) = single (s x) t y / single x t y
    simp only [single_apply,EmbeddingLike.apply_eq_iff_eq]
  have one := kill (single (s x) t)
  rwa [eq,map_div,div_eq_one] at one

theorem total_kernel (o : Orbits q s) : (total q).ker ≤ (permDiff s).range := by
  intro u hu
  let f := QuotientGroup.mk' (permDiff s).range
  have kill (v) : f (permDiff s v) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨v,rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change f u = 1
  conv_lhs => rw [← expand u,map_prod,← Finset.prod_fiberwise _ q]
  apply Finset.prod_eq_one
  intro y _
  obtain ⟨a,ha⟩ := o.onto y
  have one : (∏ x with q x = y, u x) = 1 := congrFun (MonoidHom.mem_ker.mp hu) y
  calc
    _ = ∏ x with q x = y, f (single a (u x)) :=
      Finset.prod_congr rfl fun x hx => identify o f kill _ (ha.trans (mem_filter.mp hx).2.symm)
    _ = 1 := by rw [← map_prod,← map_prod,one,map_one,map_one]

omit [Fintype Y] in
theorem norm_total (o : Orbits q s) (pos : ∀ y, e y ≠ 0) :
    (permNorm q e).ker ≤ (total q).ker := by
  intro u hu
  apply MonoidHom.mem_ker.mpr
  funext y
  obtain ⟨a,rfl⟩ := o.onto y
  have h : total q u (q a) ^ e (q a) = 1 := congrFun (MonoidHom.mem_ker.mp hu) a
  have hz := congrArg Multiplicative.toAdd h
  rw [toAdd_pow,nsmul_eq_mul,toAdd_one] at hz
  exact Multiplicative.toAdd.injective (eq_zero_of_ne_zero_of_mul_left_eq_zero
    (Int.ofNat_ne_zero.mpr (pos _)) hz)

theorem perm_one (o : Orbits q s) (pos : ∀ y, e y ≠ 0) :
    order (permDiff s) (permNorm q e) = 1 :=
  Subgroup.relIndex_eq_one.mpr ((norm_total o pos).trans (total_kernel o))

variable {A : Type} [CommGroup A] {N D : A →* A}

/-- A finite-index family of independent elements permuted in orbits
computes the Herbrand quotient of the ambient group. -/
theorem permutation (o : Orbits q s) (pos : ∀ y, e y ≠ 0)
    (i : (X → Z) →* A) (inj : Function.Injective i) [i.range.FiniteIndex]
    (cn : ∀ x, i (permNorm q e x) = N (i x)) (cd : ∀ x, i (permDiff s x) = D (i x))
    (ex : N.range ≤ D.ker) (ey : D.range ≤ N.ker) :
    order N D = order D N * ∏ y, e y := by
  have h := invariant i inj cn cd ex ey
  rwa [perm_zero q s e o,perm_one o pos,mul_one,mul_comm (∏ y, e y)] at h

end
end ACSP.Herbrand
