import ACSP.ConjugateBlocks

/-!
# From the individual characters to the unipotent test

A principal element with trivial multiplier and diagonal entries
one is a product of single-factor elements with the same property.
The diagonal trace characters are trivial on all of these.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix

variable {G B F I J k : Type*} [Group G] [CommGroup B] [Field F] [Field k]
    [Fintype J] [DecidableEq J] {P U : Subgroup G} {O : Subring F} {b : O}

theorem trace_integral (a : J → O) (X : Matrix J J O) :
    (trace (diagonal a * X)).val =
      trace (diagonal (fun j => (a j).val) * O.subtype.mapMatrix X) := by
  change O.subtype (∑ i, (diagonal a * X) i i) = _
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,diagonal_mul,map_mul,RingHom.mapMatrix_apply,Matrix.map_apply,
    Subring.subtype_apply]

theorem principal_entry (nz : b.val ≠ 0) (M : Matrix J J F)
    (mem : ∀ i j, b.val⁻¹ * (M - 1) i j ∈ O) :
    ∃ X, M = entry b X := by
  let X : Matrix J J O := of (fun i j => ⟨_,mem i j⟩)
  refine ⟨X,?_⟩
  have e : b.val • O.subtype.mapMatrix X = M - 1 := by
    ext i j
    exact mul_inv_cancel_left₀ nz _
  rw [entry_val,e,add_sub_cancel]

namespace Blocks
variable (D : Blocks P b I J B) {ψ : F → kˣ} {θ : P →* kˣ} {a : I → J → O}

def Unipotent (U : Subgroup G) : Prop :=
  ∀ g ∈ U, D.scalar g = 1 ∧ ∀ i j, D.matrix i g j j = 1

theorem diagonal_type [Finite I] (nz : b.val ≠ 0) (unip : D.Unipotent U)
    (add : ∀ z w, ψ (z+w) = ψ z * ψ w)
    (reg : ∀ i j s, j ≠ s → ((a i j).val - (a i s).val)⁻¹ ∈ O ∧ (a i j).val ≠ (a i s).val)
    (char : ∀ i X, θ (D.block i X) = ψ (b.val⁻¹ * (trace (diagonal (a i) * X)).val)) :
    Nonempty (DiagonalType P U θ O ψ b.val (fun i j => (a i j).val) B) := by
  refine ⟨⟨D.matrix,D.scalar,D.separate,reg,?_,fun g hg => (unip g hg).2,?_,?_⟩⟩
  · intro i X int
    let Y : Matrix J J O := of (fun j s => ⟨_,int j s⟩)
    have h : O.subtype.mapMatrix Y = X := rfl
    exact ⟨D.block i Y,D.scalar_block _ _,by rw [D.at_block,entry_val,h],
      fun j ne => D.off_block _ _ ne,by rw [char,trace_integral,h]⟩
  · intro g hg bound
    exact (D.mem g).mpr ⟨by rw [(unip g hg).1]; exact D.scalars.one_mem,
      fun i => principal_entry nz _ (bound i)⟩
  intro z hz
  choose X hX using D.coords z
  apply D.by_blocks (fun p => θ p = 1) (map_one _)
    (fun x y hx hy => by rw [map_mul,hx,hy,one_mul]) z (unip _ hz).1 X hX
  intro i
  have zero (j : J) : (X i) j j = 0 := by
    have e := (unip _ hz).2 i j
    rw [hX,entry_val,Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,
      smul_eq_mul,add_eq_left,mul_eq_zero] at e
    exact Subtype.ext (e.resolve_left nz)
  have tr : trace (diagonal (a i) * X i) = 0 := by
    simp [trace,diagonal_mul,zero]
  rw [char,tr,Subring.coe_zero,mul_zero,Duality.zero add]

end Blocks
end ACSP.Picard
