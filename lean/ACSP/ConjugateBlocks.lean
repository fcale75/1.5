import ACSP.PrincipalComparison

/-!
# Simultaneous integral change of basis

Conjugate all linear factors at once, keeping the multiplier fixed.
The conjugate eigenvector has the new character on the same group.
-/
namespace ACSP.Picard
open Matrix Frequency
open scoped Matrix

variable {G B F I J : Type*} [Group G] [CommGroup B] [Field F]
    [Fintype J] [DecidableEq J] {P : Subgroup G} {O : Subring F} {b : O}

namespace Blocks
variable (D : Blocks P b I J B)

theorem change_basis (C : I → GL J O) :
    ∃ (h : G) (f : P →* P), (∀ z, (f z).val = h⁻¹ * z.val * h) ∧
      ∀ i X, f (D.block i X) = D.block i ((C i).inv * X * (C i).val) := by
  obtain ⟨h,sh,mh⟩ := D.lift C
  have inv (i : I) : D.matrix i h⁻¹ = O.subtype.mapMatrix (C i).inv := by
    have e : O.subtype.mapMatrix (C i).val * O.subtype.mapMatrix (C i).inv = 1 := by
      rw [← map_mul,(C i).val_inv,map_one]
    rw [← Matrix.mul_one (D.matrix i h⁻¹),← e,← Matrix.mul_assoc,← mh,
      ← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
  have scalar (z : P) : D.scalar (h⁻¹ * z.val * h) = D.scalar z.val := by
    rw [map_mul,map_mul,map_inv,sh,inv_one,one_mul,mul_one]
  have law (z : P) (i : I) (X : Matrix J J O) (e : D.matrix i z.val = entry b X) :
      D.matrix i (h⁻¹ * z.val * h) = entry b ((C i).inv * X * (C i).val) := by
    rw [map_mul,map_mul,inv,mh,e,entry,entry,← map_mul,← map_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.add_mul,(C i).inv_val,Matrix.mul_smul,Matrix.smul_mul]
  have mem (z : P) : h⁻¹ * z.val * h ∈ P := by
    apply (D.mem _).mpr
    refine ⟨by rw [scalar]; exact ((D.mem _).mp z.property).1,fun i => ?_⟩
    obtain ⟨X,hX⟩ := D.coords z i
    exact ⟨_,law z i X hX⟩
  let f : P →* P :=
    { toFun := fun z => ⟨_,mem z⟩
      map_one' := Subtype.ext (by change h⁻¹ * 1 * h = 1; simp)
      map_mul' := fun x y => Subtype.ext (by
        change h⁻¹ * (x.val * y.val) * h = h⁻¹ * x.val * h * (h⁻¹ * y.val * h)
        group) }
  refine ⟨h,f,fun _ => rfl,fun i X => Subtype.ext (D.separate _ _ ?_ ?_)⟩
  · exact (scalar _).trans ((D.scalar_block _ _).trans (D.scalar_block _ _).symm)
  intro j
  by_cases ne : j = i
  · subst j
    exact (law _ i X (D.at_block _ _)).trans (D.at_block _ _).symm
  change D.matrix j (h⁻¹ * (D.block i X).val * h) = _
  rw [map_mul,map_mul,D.off_block _ _ ne,D.off_block _ _ ne,Matrix.mul_one,← map_mul,
    inv_mul_cancel,map_one]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {ρ : G →* V ≃ₗ[k] V} {θ : P →* kˣ} {v : V}

theorem conjugate_eigen (C : I → GL J O) (nv : v ≠ 0) (eig : Eigen (ρ.comp P.subtype) θ v) :
    ∃ (η : P →* kˣ) (w : V), w ≠ 0 ∧ Eigen (ρ.comp P.subtype) η w ∧
      ∀ i X, η (D.block i X) = θ (D.block i ((C i).inv * X * (C i).val)) := by
  obtain ⟨h,f,hf,single⟩ := D.change_basis C
  refine ⟨θ.comp f,ρ h v,(map_ne_zero_iff _ (ρ h).injective).mpr nv,?_,fun i X => ?_⟩
  · intro z
    have e : ρ (f z).val v = (θ (f z) : k) • v := eig _
    change ρ z.val (ρ h v) = (θ (f z) : k) • ρ h v
    rw [← map_smul,← e,hf,← LinearEquiv.mul_apply,← map_mul,
      ← LinearEquiv.mul_apply,← map_mul,← mul_assoc h,mul_inv_cancel_left]
  rw [MonoidHom.comp_apply,single]

end Blocks
end ACSP.Picard
