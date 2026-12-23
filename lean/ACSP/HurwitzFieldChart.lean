import ACSP.HurwitzIntegralEmbedding
import ACSP.HurwitzTransferAction
import ACSP.AdelicFactor

/-! # Transporting the adelic symplectic factor along a field isomorphism -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
open Hermitian.ScalarPoints (mapSp)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "J₆" => Fin 3 ⊕ Fin 3
open Sp
variable {F K : Type} [Field F] [Field K] [TopologicalSpace F] [TopologicalSpace K]
    (e : F ≃+* K) (ct : Continuous e) (ct' : Continuous e.symm)

def fieldSp (ct : Continuous e) (ct' : Continuous e.symm) :
    GroupSp (Fin 3) F ≃ₜ* GroupSp (Fin 3) K where
  toFun := mapSp e.toRingHom
  invFun := mapSp e.symm.toRingHom
  map_mul' := map_mul _
  left_inv g := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact e.symm_apply_apply (g.val i j)
  right_inv g := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact e.apply_symm_apply (g.val i j)
  continuous_toFun := (continuous_subtype_val.matrix_map ct).subtype_mk _
  continuous_invFun := (continuous_subtype_val.matrix_map ct').subtype_mk _

theorem fieldSp_upper (B : Shear.Mat K) (h : B.IsSymm) :
    fieldSp e ct ct' (upper (B.map e.symm) (h.map _)) = upper B h := by
  apply Subtype.ext
  change (fromBlocks 1 (B.map e.symm) 0 1).map e = fromBlocks 1 B 0 1
  have t : (B.map e.symm).map e = B := by ext; simp
  rw [fromBlocks_map,t]
  simp

variable {ι : Type} {L : LocalGroups ι}
    (j : L.Place (GroupSp (Fin 3) K))

def placeOver (ct : Continuous e) (ct' : Continuous e.symm)
    (j : L.Place (GroupSp (Fin 3) K)) : L.Place (GroupSp (Fin 3) F) :=
  ⟨j.v,(fieldSp e ct ct').trans j.chart⟩

theorem field_compatible :
    RankTransfer.Compatible e (placeOver e ct ct' j).factor.incl j.factor.incl := by
  refine ⟨1,1,one_ne_zero,?_⟩
  intro B h
  rw [mul_one,one_mul]
  have s : upper ((1 : F) • B.map e.symm) ((h.map _).smul _) =
      upper (B.map e.symm) (h.map _) :=
    Subtype.ext (congrArg (fun m => fromBlocks 1 m 0 1) (one_smul F (B.map e.symm)))
  rw [s]
  exact congrArg j.factor.incl (fieldSp_upper e ct ct' B h).symm

end
end ACSP.Hurwitz.Integral
