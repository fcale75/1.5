import ACSP.PrincipalSL

/-!
# A simultaneous principal level for the unitary group

Use the product over all places above t. A determinant-one lift at
one place can be inserted with identity matrices everywhere else.
Thus the full special linear condition is automatic at this level.
-/
namespace ACSP.Depth
open Matrix Sp Shear Picard
open scoped Matrix

variable {P : Type*} [Field P] (O : Subring P) (I : Type*) (t n : ℕ)

abbrev Standard := I → principal ((t:O)^(n+1))

variable [TopologicalSpace P]

def entryMap (i : I) : Standard O I t n →* Mat P where
  toFun h := O.subtype.mapMatrix (h i).val.val
  map_one' := map_one O.subtype.mapMatrix
  map_mul' _ _ := map_mul O.subtype.mapMatrix _ _

omit [TopologicalSpace P] in
theorem mapped_formula (X : Mat O) :
    O.subtype.mapMatrix (1 + (t:O)^(n+1) • X) =
      g (t:P) n (O.subtype.mapMatrix X) := by
  unfold g
  rw [map_add,map_one]
  congr 1

noncomputable def standard : Level O I t n (Standard O I t n) where
  val := entryMap O I t n
  inj := by
    intro x y eq
    funext i
    apply Subtype.ext
    apply Subtype.ext
    ext a b
    exact congrArg (fun M : Mat P => M a b) (congrFun eq i)
  cont := by
    intro i
    have c₁ : Continuous (fun h : SpecialLinearGroup (Fin 3) O => h.val) := continuous_subtype_val
    have c₂ : Continuous (fun h : principal ((t:O)^(n+1)) => h.val) := continuous_subtype_val
    have c : Continuous (fun h : Standard O I t n => (h i).val.val) :=
      c₁.comp (c₂.comp (continuous_apply i))
    exact continuous_matrix fun a b => continuous_subtype_val.comp (c.matrix_elem a b)
  Y h i := O.subtype.mapMatrix (h i).property.choose
  integral h i := ⟨_,rfl⟩
  formula := by
    intro h i
    change O.subtype.mapMatrix (h i).val.val = _
    exact (congrArg O.subtype.mapMatrix (h i).property.choose_spec).trans (mapped_formula _ _ _ _)

variable {O I t n}

theorem standard_direction (ht : (t:P) ≠ 0) (x : Standard O I t n) (i : I) (X : Mat O)
    (eq : (x i).val.val = 1 + (t:O)^(n+1) • X) :
    (standard O I t n).Y x i = O.subtype.mapMatrix X := by
  have e := ((standard O I t n).formula x i).symm
  change _ = O.subtype.mapMatrix (x i).val.val at e
  rw [eq,mapped_formula] at e
  exact smul_right_injective _ (pow_ne_zero _ ht) (add_left_cancel e)

theorem standard_full (O : Subring P) (I : Type) (ht : (t:P) ≠ 0) (a : ℕ) :
    FullSL (standard O I t (2*a)) := by
  classical
  intro i X det
  let m : principal ((t:O)^(2*a+1)) := ⟨⟨_,det⟩,X,rfl⟩
  let x : Standard O I t (2*a) := fun j => if j = i then m else 1
  refine ⟨x,standard_direction ht x i X (by simp only [x,ite_true]; rfl),?_⟩
  intro j hj
  rw [standard_direction ht x j 0 (by simp [x,hj]),map_zero]

theorem standard_compact [IsTopologicalRing P] [T2Space P] [CompactSpace O] :
    CompactSpace (Standard O I t n) := by
  have := compact_principal ((t:O)^(n+1))
  infer_instance

theorem standard_disconnected [TotallyDisconnectedSpace P] :
    TotallyDisconnectedSpace (Standard O I t n) := by
  have := disconnected_principal ((t:O)^(n+1))
  infer_instance

end ACSP.Depth
