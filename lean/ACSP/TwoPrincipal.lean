import ACSP.SimTorus

/-!
# Averaging for GL₂ at a prescribed place

Use one matrix factor and the trivial multiplier. The principal group is
compact, so its finite quotient orders are invertible in characteristic zero.
-/
namespace ACSP.Picard.GLTwo
open Matrix
open scoped Matrix
noncomputable section

abbrev Bin (R : Type) := Matrix (Fin 2) (Fin 2) R

variable {F : Type} [Field F] {O : Subring F} {b : O}

abbrev InvertibleLevel (b : O) := ∀ X : Bin O, IsUnit (1 + b • X)

theorem entry_mul (b : O) (X Y : Bin O) :
    entry b X * entry b Y = entry b (X + (1 + b • X) * Y) := by
  unfold entry
  rw [← map_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,smul_add,add_assoc]

theorem entry_inv (good : InvertibleLevel b) (g : GL (Fin 2) F)
    (X : Bin O) (eq : g.val = entry b X) : ∃ Y, (g⁻¹).val = entry b Y := by
  let C : GL (Fin 2) O := (good X).unit
  have hc : C.val = 1 + b • X := (good X).unit_spec
  have eg : g = GeneralLinearGroup.map O.subtype C := by
    apply Units.ext
    change g.val = O.subtype.mapMatrix C.val
    rw [eq,hc]
    rfl
  have e := C.inv_val
  rw [hc,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul] at e
  have h : C.inv = 1 + b • (-(C.inv * X)) := by
    rw [smul_neg,← sub_eq_add_neg,eq_sub_iff_add_eq]
    exact e
  refine ⟨-(C.inv * X),?_⟩
  rw [eg,← map_inv]
  exact congrArg O.subtype.mapMatrix h

def principal (b : O) (good : InvertibleLevel b) : Subgroup (GL (Fin 2) F) where
  carrier := {g | ∃ X : Bin O, g.val = entry b X}
  one_mem' := ⟨0,by simp [entry]⟩
  mul_mem' := by
    rintro x y ⟨X,hX⟩ ⟨Y,hY⟩
    exact ⟨_,by rw [Units.val_mul,hX,hY]; exact entry_mul b X Y⟩
  inv_mem' := by
    rintro x ⟨X,hX⟩
    exact entry_inv good x X hX

def blocks (b : O) (good : InvertibleLevel b) :
    Blocks (principal b good) b Unit (Fin 2) Unit where
  matrix _ := Units.coeHom _
  scalar := 1
  separate _ _ _ h := Units.ext (h ())
  scalars := ⊤
  mem _ := ⟨fun h => ⟨trivial,fun _ => h⟩,fun h => h.2 ()⟩
  lift C := ⟨GeneralLinearGroup.map O.subtype (C ()),rfl,by rintro ⟨⟩; rfl⟩
  unit := good

variable (good : InvertibleLevel b)

theorem unipotent : (blocks b good).Unipotent (upperOnes (Fin 2) F) :=
  fun _ hx => ⟨rfl,fun _ => hx.2⟩

abbrev integral (O : Subring F) := GeneralLinearGroup.map (n := Fin 2) O.subtype

theorem principal_subset :
    (principal b good : Set (GL (Fin 2) F)) ⊆ Set.range (integral O) := by
  rintro g ⟨X,eq⟩
  refine ⟨(good X).unit,Units.ext ?_⟩
  change O.subtype.mapMatrix (good X).unit.val = g.val
  rw [IsUnit.unit_spec,eq]
  rfl

variable [TopologicalSpace F]

theorem disconnected [TotallyDisconnectedSpace F] :
    TotallyDisconnectedSpace (principal b good) := by
  have : TotallyDisconnectedSpace (Bin F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → F))
  rw [totallyDisconnectedSpace_iff]
  have c : Continuous (fun g : principal b good => g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact isTotallyDisconnected_of_image c.continuousOn
    (fun _ _ h => Subtype.ext (Units.ext h)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)

variable [IsTopologicalRing F] [T2Space F] [CompactSpace O]

theorem integral_compact : IsCompact (Set.range (integral O)) := by
  have : CompactSpace (Bin O) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → O))
  apply isCompact_range
  apply Units.continuous_map
  exact continuous_id.matrix_map continuous_subtype_val

theorem compact : CompactSpace (principal b good) := by
  have : CompactSpace (Bin O) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → O))
  have ct : Continuous (entry (J := Fin 2) b) := by
    have c : Continuous (fun X : Bin O => 1 + b • X) :=
      continuous_const.add (continuous_const_smul b)
    exact c.matrix_map continuous_subtype_val
  have eq : (principal b good : Set (GL (Fin 2) F)) =
      Units.val ⁻¹' Set.range (entry b) := by
    ext g
    exact exists_congr fun _ => eq_comm
  apply isCompact_iff_compactSpace.mp
  apply integral_compact.of_isClosed_subset _ (principal_subset good)
  rw [eq]
  exact (isCompact_range ct).isClosed.preimage Units.continuous_val

theorem orders {k : Type*} [Field k] [CharZero k]
    (N : OpenNormalSubgroup (principal b good)) :
    (Nat.card (principal b good ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0 := by
  have _ := compact good
  have _ := N.toOpenSubgroup.toSubgroup.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

end
end ACSP.Picard.GLTwo
