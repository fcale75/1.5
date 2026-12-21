import ACSP.LayerRepresentatives
import ACSP.PrincipalBlocks

/-!
# The principal layer from an embedding of the full linear group

The deeper level, scalar inclusion and normalization are hypotheses
on the adelic level itself. Invertibility and the reduction to the
additive matrix quotient follow from the indicated ring conditions.
-/
namespace ACSP.Balls.OddPlace
open Matrix ClassSet Sp.Line Picard
open scoped Matrix
noncomputable section
variable {A T k : Type} [Group A] [Group T] [TopologicalSpace T]
    [Field k] {Δ : Subgroup T} {e : T →* A} {U : Subgroup A}
    (v : OddPlace T k Δ) (m : ℕ)

theorem depth_unit (units : ∀ a, v.red a ≠ 0 → IsUnit a)
    (zero : v.red ⟨_,v.int⟩ = 0) (X : Matrix (Fin 2) (Fin 2) v.O) :
    IsUnit (1 + v.depth m • X) := by
  have small : v.red.mapMatrix (v.depth m • X) = 0 := by
    ext i j
    change v.red (v.depth m * X i j) = 0
    rw [map_mul,depth,map_pow,zero,zero_pow (Nat.succ_ne_zero _),zero_mul]
  apply (isUnit_iff_isUnit_det _).mpr
  apply units
  rw [RingHom.map_det,map_add,map_one,small,add_zero,det_one]
  exact one_ne_zero

theorem next_matrix (X : Matrix (Fin 2) (Fin 2) v.O) (red : X.map v.red = 0) :
    ∃ Y, entry (v.depth m) X = entry (v.depth m * (⟨_,v.int⟩ : v.O)) Y := by
  have ker (i j) : v.π.inv * (X i j).val ∈ v.O :=
    v.ker _ (congrArg (fun A => A i j) red)
  let Y : Matrix (Fin 2) (Fin 2) v.O := of (fun i j => ⟨_,ker i j⟩)
  have eq : (⟨_,v.int⟩ : v.O) • Y = X := by
    ext i j
    change v.π.val * (v.π.inv * (X i j).val) = (X i j).val
    rw [← mul_assoc,v.π.val_inv,one_mul]
  exact ⟨Y,by rw [entry,entry,mul_smul,eq]⟩

theorem matrices (units : ∀ a, v.red a ≠ 0 → IsUnit a)
    (zero : v.red ⟨_,v.int⟩ = 0) (two : (2:v.F) ≠ 0)
    (j : GL (Fin 2) v.P →* A)
    (onSL : ∀ (h : GL (Fin 2) v.P) (g : SL v.P), h.val = g.val → j h = e (v.i g))
    (norm : ∀ h : GL (Fin 2) v.P, ∀ X, h.val = entry (v.depth m) X → j h ∈ Subgroup.normalizer (U : Set A))
    (next : ∀ h : GL (Fin 2) v.P, ∀ Y, h.val = entry (v.depth m * (⟨_,v.int⟩ : v.O)) Y → j h ∈ U)
    (center : ∀ h : GL (Fin 2) v.P, ∀ a : v.P, h.val = a • (1 : Matrix (Fin 2) (Fin 2) v.P) → j h ∈ U) :
    ∃ D : PrincipalMatrices e U v m,
      ∀ h : GL (Fin 2) v.P, ∀ X, h.val = entry (v.depth m) X → D.p X = j h := by
  let p := fun X => GeneralLinearGroup.map v.O.subtype (v.depth_unit m units zero X).unit
  have hp (X) : (p X).val = entry (v.depth m) X := by
    change v.O.subtype.mapMatrix (v.depth_unit m units zero X).unit.val = _
    rw [IsUnit.unit_spec]
    rfl
  refine ⟨⟨units,zero,two,fun X => j (p X),fun X => norm _ X (hp X),?_,?_,?_,?_⟩,?_⟩
  · intro X Y
    rw [← map_mul]
    apply congrArg j
    apply Units.ext
    rw [Units.val_mul,hp,hp,hp,entry,entry,entry,← map_mul]
    congr 1
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
      Matrix.mul_smul,smul_add]
    abel
  · intro X hx
    obtain ⟨Y,hY⟩ := v.next_matrix m X hx
    exact next _ Y ((hp X).trans hY)
  · intro s
    apply center _ (1 + (v.depth m).val*s.val)
    rw [hp,entry_val,add_smul,one_smul,mul_smul]
    have e1 : v.O.subtype.mapMatrix (s • (1 : Matrix (Fin 2) (Fin 2) v.O)) =
        s.val • (1 : Matrix (Fin 2) (Fin 2) v.P) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [one_apply]
    rw [e1]
  · intro X g hg
    apply onSL
    rw [hp,entry_val]
    exact hg.symm
  intro h X he
  exact congrArg j (Units.ext ((hp X).trans he.symm))

end
end ACSP.Balls.OddPlace
