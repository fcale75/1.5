import ACSP.LineDivideSection

/-! # Fibre coordinates for powers of a line bundle

Choose coordinates in degree one so that the distinguished section is
one off its zero. Inductively scale the remaining fibre coordinates
so that the chosen tensor pairings become ordinary multiplication. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

open scoped Classical
variable {E : ℕ → X.Modules}

structure SectionPowers (p : X ⟶ Spec (CommRingCat.of k))
    (r : P → (Spec (CommRingCat.of k) ⟶ X)) (E : ℕ → X.Modules) where
  basis : ∀ n, PointFrames p r (E n)
  pair : ∀ n, TensorPairing (E n) (E 1) (E (n+1))
  unit : Sections p (E 1) ⊤
  zero : (basis 1).ZeroLocus unit

namespace SectionPowers
variable (D : SectionPowers p r E)

def first (x : P) : kˣ :=
  if h : x = 0 then 1 else (Units.mk0 _ (D.zero.2 x h))⁻¹

def scale : ℕ → P → kˣ
  | 0, _ => 1
  | 1, x => D.first x
  | n+2, x => scale (n+1) x * D.first x /
      (D.basis (n+2)).tensorScalar (D.basis (n+1)) (D.basis 1) (D.pair (n+1)) x

def read (n : ℕ) (x : P) (h : origin (r x) ∈ U) : Sections p (E n) U →ₗ[k] k :=
  (D.scale n x).val • (D.basis n).ev x h

theorem read_zero (n : ℕ) (x : P) (h : origin (r x) ∈ U) (s : Sections p (E n) U) :
    D.read n x h s = 0 ↔ (D.basis n).ev x h s = 0 := by
  change (D.scale n x).val * _ = 0 ↔ _
  exact mul_eq_zero.trans (or_iff_right (Units.ne_zero _))

theorem read_unit (x : P) (ne : x ≠ 0) : D.read 1 x (U := ⊤) trivial D.unit = 1 := by
  change (D.first x).val * _ = 1
  unfold first
  rw [dite_eq_right ne]
  exact Units.inv_mul _

theorem read_res (n : ℕ) (x : P) (i : V ≤ U) (h : origin (r x) ∈ V)
    (s : Sections p (E n) U) :
    D.read n x h (LocalFrameMap.res _ i s) = D.read n x (i h) s := by
  simp only [read,LinearMap.smul_apply,PointFrames.ev_restrict]

theorem read_coeff (n : ℕ) (x : P) (h : origin (r x) ∈ U) (a : Γ(X,U)) (s : Γ(E n,U)) :
    D.read n x h (a • s) = value (r x) h a * D.read n x h s := by
  simp only [read,LinearMap.smul_apply,PointFrames.ev_mul,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem read_pair {n : ℕ} (pos : 0 < n) (x : P) (h : origin (r x) ∈ U)
    (s : Γ(E n,U)) (t : Γ(E 1,U)) :
    D.read (n+1) x h ((D.pair n).mul U s t) = D.read n x h s * D.read 1 x h t := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [read,LinearMap.smul_apply,smul_eq_mul]
  rw [PointFrames.ev_tensor _ (D.basis (m+1)) (D.basis 1) (D.pair (m+1)),scale,show D.scale (m.succ+1) x =
      D.scale m.succ x * D.first x /
        (D.basis (m.succ+1)).tensorScalar (D.basis m.succ) (D.basis 1) (D.pair m.succ) x by rfl,
    Units.val_div_eq_div_val,Units.val_mul]
  rw [mul_comm (_ * _ : k) (Units.val _),← mul_assoc,div_mul_cancel₀ _ (Units.ne_zero _)]
  exact mul_mul_mul_comm _ _ _ _

end SectionPowers
end
end ACSP.Inversion.ProjectivePair.Cech
