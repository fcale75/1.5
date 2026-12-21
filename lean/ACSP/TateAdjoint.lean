import ACSP.TateImage
import ACSP.ThetaOrbit
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Exactness and the commutator pairing on p-torsion

The image of the dual isogeny is the whole kernel. Testing the pairing
against this image detects the image under the original isogeny.
-/
namespace ACSP.Arithmetic.Dihedral.Tate
open Sp Matrix Module
open scoped Matrix Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]
    {b c : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)} {T : Isogeny b}

structure Dual (T : Isogeny b) (c : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)) : Prop where
  reduce : ∀ x, red (T.C x) = c (red x)
  adj : ∀ x y, form (c x) y = form x (b y)

variable (d : Dual T c)

include d in
theorem Dual.exact : c.range = b.ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := onto y
    rw [LinearMap.mem_ker,← d.reduce,← T.reduce,T.right]
    ext j
    simp [red]
  · intro hx
    obtain ⟨y,rfl⟩ := onto x
    have hz : red (T.B y) = red 0 := by
      rw [T.reduce,LinearMap.mem_ker.mp hx]
      ext j
      simp [red]
    obtain ⟨z,he⟩ := same_red hz
    rw [sub_zero,← T.right] at he
    exact ⟨red z,(d.reduce z).symm.trans (congrArg red (T.injective he).symm)⟩

include d in
theorem Dual.isotropic (x y : Vec I (ZMod p)) : form (b x) (b y) = 0 := by
  obtain ⟨z,rfl⟩ := onto x
  have f : c (b (red z)) = 0 := by
    rw [← T.reduce,← d.reduce,T.left]
    ext j
    simp [red]
  rw [← d.adj,f]
  simp [form]

theorem matrix_rank (f : Vec I (ZMod p) →ₗ[ZMod p] Vec I (ZMod p)) :
    (LinearMap.toMatrix' f).rank = finrank (ZMod p) f.range := by
  have e : (LinearMap.toMatrix' f).mulVecLin = f :=
    LinearMap.ext (LinearMap.toMatrix'_mulVec f)
  rw [Matrix.rank,e]

include d in
theorem Dual.rank_eq : finrank (ZMod p) c.range = finrank (ZMod p) b.range := by
  have e : (LinearMap.toMatrix' c)ᵀ * J I (ZMod p) = J I (ZMod p) * LinearMap.toMatrix' b := by
    apply ext_of_mulVec_single
    intro j
    ext i
    rw [← mulVec_mulVec,← mulVec_mulVec,LinearMap.toMatrix'_mulVec,mulVec_transpose]
    have h := d.adj (Pi.single i 1) (Pi.single j 1)
    rw [form,form,single_dotProduct,one_mul] at h
    rw [← h]
    simp [vecMul,dotProduct,LinearMap.toMatrix'_apply,mul_comm]
  have r := congrArg Matrix.rank e
  rw [rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_J _ _),rank_transpose,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_J _ _),matrix_rank,matrix_rank] at r
  exact r

include d in
theorem Dual.rank : finrank (ZMod p) b.range = Fintype.card I := by
  have h := b.finrank_range_add_finrank_ker
  unfold Vec at h
  rw [← d.exact,d.rank_eq,finrank_pi,Fintype.card_sum] at h
  simpa only [← two_mul, Nat.mul_right_inj (by decide : 2 ≠ 0)] using h

include d in
theorem Dual.size : Nat.card b.range = p ^ Fintype.card I := by
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,d.rank]

include d in
theorem Dual.separates {k : Type} [Field k] {a : Vec I (ZMod p) → Vec I (ZMod p) → kˣ}
    (pairing : ∀ x y z, (a x y : k) / (a y x : k) = (a x z : k) / (a z x : k) →
      form x y = form x z) : Theta.Separates a (b.ker : Set (Vec I (ZMod p))) := by
  intro m n eq
  change b (m-n) = 0
  rw [map_sub,sub_eq_zero]
  ext j
  let v := J I (ZMod p) *ᵥ Sp.basis (ZMod p) j
  have hv : c v ∈ b.ker := d.exact ▸ LinearMap.mem_range_self c v
  have h := pairing (c v) m n (congrFun eq ⟨c v,hv⟩)
  rw [d.adj,d.adj] at h
  exact (partner j (b m)).symm.trans (h.trans (partner j (b n)))

end
end ACSP.Arithmetic.Dihedral.Tate
