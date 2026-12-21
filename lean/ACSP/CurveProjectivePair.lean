import ACSP.CurveDivisionAction
import ACSP.CurveWeilPullback

/-! # Translation on the sections of a line bundle on the elliptic curve

For a subgroup killed by n, choose any lifts of translations on
sections. The scalar in the commutator is independent of the lifts.
The comparison lemma applies both to tensor powers and to pullback.
-/
namespace ACSP.Inversion.HamiltonCurve
open scoped Classical
noncomputable section
variable {k V W : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]

structure Translations (k V : Type) [Field k] [CharP k 2] [AddCommGroup V] [Module k V] (n : ℕ) where
  nonzero : Nontrivial V
  op : Points k → V ≃ₗ[k] V
  product : ∀ x y, n • x = 0 → n • y = 0 →
    ∃ c : kˣ, ∀ z, op x (op y z) = c.val • op (x+y) z

namespace Translations
variable {n m : ℕ} (L : Translations k V n)

theorem scalar (x y : Points k) (hx : n • x = 0) (hy : n • y = 0) :
    ∃ c : kˣ, ∀ z, L.op x (L.op y z) = c.val • L.op y (L.op x z) := by
  obtain ⟨a,ha⟩ := L.product x y hx hy
  obtain ⟨b,hb⟩ := L.product y x hy hx
  refine ⟨a/b,fun z => ?_⟩
  rw [ha,hb,add_comm y x,smul_smul,Units.val_div_eq_div_val,div_mul_cancel₀ _ b.ne_zero]

def pair (x y : Points k) : Additive kˣ :=
  if h : n • x = 0 ∧ n • y = 0 then .ofMul (L.scalar x y h.1 h.2).choose else 0

theorem law {x y : Points k} (hx : n • x = 0) (hy : n • y = 0) (z : V) :
    L.op x (L.op y z) = (L.pair x y).toMul.val • L.op y (L.op x z) := by
  rw [pair,dite_eq_left ⟨hx,hy⟩]
  exact (L.scalar x y hx hy).choose_spec z

theorem unique {x y : Points k} (hx : n • x = 0) (hy : n • y = 0)
    (b : Additive kˣ) (h : ∀ z, L.op x (L.op y z) = b.toMul.val • L.op y (L.op x z)) :
    L.pair x y = b := by
  have := L.nonzero
  obtain ⟨z,nz⟩ := exists_ne (0:V)
  have ne := (L.op y).map_ne_zero_iff.mpr ((L.op x).map_ne_zero_iff.mpr nz)
  exact Additive.toMul.injective (Units.ext (smul_left_injective k ne
    ((L.law hx hy z).symm.trans (h z))))

theorem alt {x : Points k} (hx : n • x = 0) : L.pair x x = 0 := by
  apply L.unique hx hx
  intro z
  exact (one_smul k _).symm

theorem skew {x y : Points k} (hx : n • x = 0) (hy : n • y = 0) :
    L.pair y x = - L.pair x y := by
  apply L.unique hy hx
  intro z
  rw [L.law hx hy,smul_smul]
  change _ = (((L.pair x y).toMul⁻¹).val * _) • _
  rw [Units.val_inv_eq_inv_val,inv_mul_cancel₀ (L.pair x y).toMul.ne_zero,one_smul]

theorem add_left {x y z : Points k} (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    L.pair (x+y) z = L.pair x z + L.pair y z := by
  obtain ⟨a,ha⟩ := L.product x y hx hy
  apply L.unique (by rw [smul_add,hx,hy,add_zero]) hz
  intro v
  apply smul_right_injective V a.ne_zero
  dsimp only
  rw [← ha,L.law hy hz,map_smul,L.law hx hz,ha,map_smul]
  rw [toMul_add,Units.val_mul]
  simp only [smul_smul]
  congr 1
  ring

theorem add_right {x y z : Points k} (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0) :
    L.pair x (y+z) = L.pair x y + L.pair x z := by
  rw [L.skew (x := y+z) (by rw [smul_add,hy,hz,add_zero]) hx,L.add_left hy hz hx,
    L.skew hx hy,L.skew hx hz,neg_add,neg_neg,neg_neg]

theorem multiple {x y : Points k} (hx : n • x = 0) (hy : n • y = 0) (a : ℕ) :
    L.pair (a • x) y = a • L.pair x y := by
  induction a with
  | zero =>
    have e := L.add_left (x := 0) (smul_zero n) (smul_zero n) hy
    rw [zero_add] at e
    rw [zero_smul,zero_smul]
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  | succ a ih =>
    rw [succ_nsmul,L.add_left (by rw [smul_comm,hx,smul_zero]) hx hy,ih,succ_nsmul]

theorem compare (M : Translations k W m) (d : ℕ) (f : V → W)
    (hom : ∀ c : k, ∀ z, f (c • z) = c^d • f z) (nz : ∃ z, f z ≠ 0)
    {x y u v : Points k} (hx : n • x = 0) (hy : n • y = 0) (hu : m • u = 0) (hv : m • v = 0)
    (fx : ∃ a : kˣ, ∀ z, f (L.op x z) = a.val • M.op u (f z))
    (fy : ∃ b : kˣ, ∀ z, f (L.op y z) = b.val • M.op v (f z)) :
    M.pair u v = d • L.pair x y := by
  obtain ⟨a,ha⟩ := fx
  obtain ⟨b,hb⟩ := fy
  obtain ⟨z,hz⟩ := nz
  have e := congrArg f (L.law hx hy z)
  rw [ha,hb,map_smul,M.law hu hv,hom,hb,ha,map_smul] at e
  simp only [smul_smul] at e
  have ne := (M.op v).map_ne_zero_iff.mpr ((M.op u).map_ne_zero_iff.mpr hz)
  have eq := smul_left_injective k ne e
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_nsmul,Units.val_pow_eq_pow_val]
  apply mul_left_cancel₀ (mul_ne_zero a.ne_zero b.ne_zero)
  linear_combination eq

end Translations
end
end ACSP.Inversion.HamiltonCurve
