import ACSP.CurveSectionRatios

/-! # The case of a section with as many distinct zeros as its degree -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n m : ℕ}

omit [CharP k 2] in
theorem vanishes_sub {z w : Space k n} {P : Points k}
    (a : vanishes z P) (b : vanishes w P) : vanishes (z-w) P := by
  cases P with
  | zero =>
    rw [vanishes] at a b ⊢
    have pos : 0 < n := Nat.zero_lt_of_lt a
    have ha := (bound (n := n-1) z.1.val z.2.val).mp (Nat.le_sub_one_of_lt a)
    have hb := (bound (n := n-1) w.1.val w.2.val).mp (Nat.le_sub_one_of_lt b)
    have h : (poly (z-w)).natDegree ≤ n-1 := (bound _ _).mpr
      ⟨Submodule.sub_mem _ ha.1 hb.1,Submodule.sub_mem _ ha.2 hb.2⟩
    omega
  | some x y h =>
    change read z x y = 0 at a
    change read w x y = 0 at b
    change read (z-w) x y = 0
    rw [read_sub,a,b,sub_self]

omit [CharP k 2] in
theorem one_vanishes (pos : 0 < n) (P : Points k) :
    vanishes (one k n) P ↔ P = 0 := by
  cases P with
  | zero =>
    have e : (poly (one k n)).natDegree = 0 := by simp [poly,one,make,normPoly]
    rw [vanishes,e]
    exact iff_of_true pos rfl
  | some x y h =>
    exact iff_of_false (fun e => one_ne_zero ((read_one x y).symm.trans
      (show read (one k n) x y = 0 from e))) (Affine.Point.some_ne_zero h)

omit [CharP k 2] in
theorem full_order (k : Type) [Field k] (large : 2 ≤ n) :
    ∃ z : Space k n, (poly z).natDegree = n := by
  rcases Nat.even_or_odd n with ⟨a,e⟩|⟨a,e⟩
  · have h : (normPoly (X^a : k[X]) 0).natDegree = n := by
      simp [normPoly,natDegree_pow]
      omega
    exact ⟨make _ _ h.le,h⟩
  have h : (normPoly (0 : k[X]) (X^(a-1))).natDegree = n := by
    rw [norm_degree (pow_ne_zero _ X_ne_zero),natDegree_X_pow,natDegree_zero]
    omega
  exact ⟨make _ _ h.le,h⟩

variable [IsAlgClosed k]
    {f g : Space k n →ₗ[k] Space k m}
    (same : ∀ z P, vanishes (f z) P ↔ vanishes (g z) P)

include same in
theorem compare_saturated (w : Space k n) (nw : g w ≠ 0)
    (full : m ≤ (zeros (g w)).card) : ∃ c : kˣ, ∀ u, f u = c.val • g u := by
  obtain ⟨c,x,hx,root⟩ := compare_at same w nw
  let d := difference f g c.val
  have zero : d w = 0 := by
    by_contra nz
    have sub : zeros (g w) ⊆ zeros (d w) := by
      intro P hP
      have v := ((zeros_mem _ _).mp hP).2
      exact (zeros_mem _ _).mpr ⟨nz,vanishes_sub ((same w P).mpr v) ((scale _ c.ne_zero _).mpr v)⟩
    have eq := Finset.eq_of_subset_of_card_le sub ((zeros_bound nz).trans full)
    have back (P : Points k) (v : vanishes (d w) P) : vanishes (g w) P := by
      have mem := (zeros_mem _ _).mpr ⟨nz,v⟩
      rw [← eq] at mem
      exact ((zeros_mem _ _).mp mem).2
    obtain ⟨y,hy⟩ := all_x x
    apply hx
    rw [root_iff _ hy] at root ⊢
    exact root.imp (back _) (back _)
  exact ⟨c,agree_one same w nw zero⟩

end
end ACSP.Inversion.HamiltonCurve.Pole
