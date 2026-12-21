import ACSP.Inertia
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Odd order on an integral 2-adic lattice

An odd power of a wild inertia element belongs to the kernel modulo 2.
In that kernel, squaring gains a power of 2. Consequently all odd powers
agree modulo the next power of 2. Since some odd power is arbitrarily
close to the identity, the original element of the kernel is trivial.
-/
namespace ACSP.Inertia
open Matrix Filter Topology

private lemma gain {A : Type*} [Ring A] {x : A} {n : ℕ} (hn : 0 < n)
    (h : 2^n ∣ x - 1) {m : ℕ} (hm : Odd m) : 2^(n+1) ∣ x^m - x := by
  have h2 : 2 ∣ x + 1 := by
    have low : 2 ∣ x - 1 := (pow_one (2:A) ▸ pow_dvd_pow (2:A) hn).trans h
    rw [show x + 1 = x - 1 + 2 by rw [← one_add_one_eq_two]; abel]
    exact dvd_add low (dvd_refl _)
  have sq : 2^(n+1) ∣ x^2 - 1 := by
    rw [← one_pow 2 (M := A), (Commute.one_right x).sq_sub_sq]
    obtain ⟨a,ha⟩ := h2
    obtain ⟨b,hb⟩ := h
    refine ⟨a*b,?_⟩
    rw [ha,hb,pow_succ',mul_assoc,← mul_assoc a,
        ((Commute.ofNat_left 2 a).pow_left n).symm.eq,mul_assoc,mul_assoc]
  obtain ⟨k,rfl⟩ := hm
  rw [pow_succ x,pow_mul,show (x^2)^k * x - x = ((x^2)^k - 1)*x by rw [sub_mul,one_mul],
      ← mul_geom_sum]
  exact (sq.mul_right _).mul_right _

variable {R W : Type*} [CommRing R] [Group W] [TopologicalSpace W]

private lemma entry {n : ℕ} {X : Matrix (Fin 2) (Fin 2) R} :
    2^n ∣ X ↔ ∀ i j, (2:R)^n ∣ X i j := by
  have mul (Y : Matrix (Fin 2) (Fin 2) R) : 2^n * Y = (2:R)^n • Y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc,ih,two_mul,pow_succ',mul_smul,two_smul]
  constructor
  · rintro ⟨Y,rfl⟩ i j
    rw [mul]
    exact ⟨Y i j,rfl⟩
  · intro h
    choose y hy using h
    refine ⟨Matrix.of y,?_⟩
    rw [mul]
    exact Matrix.ext (fun i j => hy i j)

/-- The property used of wild inertia at a place of odd residue
characteristic. Every neighbourhood of one meets the odd powers of w. -/
def OddPowers (W : Type*) [Group W] [TopologicalSpace W] : Prop :=
  ∀ w : W, ∀ V ∈ 𝓝 (1:W), ∃ m : ℕ, Odd m ∧ w^m ∈ V

theorem odd_powers_of_index {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (odd : ∀ N : OpenNormalSubgroup G, Odd N.toOpenSubgroup.toSubgroup.index) :
    OddPowers G := by
  intro w V hV
  obtain ⟨U,h,op,one⟩ := mem_nhds_iff.mp hV
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op one
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  exact ⟨M.index, odd N, h (sub (M.pow_index_mem w))⟩

theorem odd_order [TopologicalSpace R] [IsTopologicalRing R]
    (op : ∀ n : ℕ, IsOpen {x : R | (2:R)^n ∣ x})
    (sep : ∀ x : R, (∀ n : ℕ, (2:R)^n ∣ x) → x = 0)
    (odd : OddPowers W) (ρ : W →* GL (Fin 2) R)
    (cont : ∀ i j, Continuous (fun w => (ρ w).val i j)) (w : W) :
    ∃ m : ℕ, Odd m ∧ ρ w ^ m = 1 := by
  have close (v : W) (n : ℕ) : ∃ m : ℕ, Odd m ∧ 2^n ∣ (ρ v).val ^ m - 1 := by
    have near : ∀ᶠ u in 𝓝 (1:W), 2^n ∣ (ρ u).val - 1 := by
      simp only [entry, eventually_all,Matrix.sub_apply]
      intro i j
      apply ((cont i j).sub continuous_const).continuousAt.eventually
        ((op n).eventually_mem _)
      simp
    obtain ⟨m,hm,eq⟩ := odd v _ near
    change 2^n ∣ (ρ (v^m)).val - 1 at eq
    exact ⟨m,hm,by simpa only [map_pow,Units.val_pow_eq_pow_val] using eq⟩
  obtain ⟨m,hm,h⟩ := close w 1
  refine ⟨m,hm,?_⟩
  rw [← map_pow]
  apply Units.ext
  apply sub_eq_zero.mp
  have all (n : ℕ) : 2^n ∣ (ρ (w^m)).val - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n = 0
      · subst n
        simpa only [map_pow,Units.val_pow_eq_pow_val] using h
      obtain ⟨k,hk,e⟩ := close (w^m) (n+1)
      simpa using dvd_sub e (gain (Nat.pos_of_ne_zero hn) ih hk)
  ext i j
  exact sep _ (fun n => entry.mp (all n) i j)

end ACSP.Inertia
