import ACSP.SimPrincipal

/-!
# Compactness and quotient orders for the general linear factors

The principal group is closed in the product of the integral groups.
Its faithful matrix entries have the same congruence filtration as
those used for the special linear group. This gives the finite
quotient orders required for averaging.
-/
namespace ACSP.Picard.Sim
open Matrix Shear Depth Filter Topology
open scoped Matrix
noncomputable section

variable {F I : Type} [Field F] {O : Subring F} {b : O} (good : InvertibleLevel b)

theorem principal_subset :
    (principal I b good : Set (GroupAt F I)) ⊆ Set.range (integral O) := by
  intro g hg
  choose X eq using hg.2
  refine ⟨fun i => (good (X i)).unit,Prod.ext hg.1.symm ?_⟩
  funext i
  apply Units.ext
  change O.subtype.mapMatrix (good (X i)).unit.val = (g.2 i).val
  rw [IsUnit.unit_spec,eq]
  rfl

variable [TopologicalSpace F]

theorem block_cont (i : I) : Continuous (blockMap (F := F) i) :=
  Units.continuous_val.comp ((continuous_apply i).comp continuous_snd)

variable [IsTopologicalRing F] [T2Space F] [CompactSpace O]

theorem compact : CompactSpace (principal I b good) := by
  have : CompactSpace (Mat O) := inferInstanceAs (CompactSpace (Fin 3 → Fin 3 → O))
  have ct : Continuous (entry (J := Fin 3) b) := by
    have c : Continuous (fun X : Mat O => 1 + b • X) :=
      continuous_const.add (continuous_const_smul b)
    exact c.matrix_map continuous_subtype_val
  have cl := (isCompact_range ct).isClosed
  have eq : (principal I b good : Set (GroupAt F I)) =
      {g | g.1 = 1} ∩ ⋂ i : I, (blockMap i) ⁻¹' Set.range (entry b) := by
    ext g
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_preimage,
      Set.mem_range]
    exact and_congr Iff.rfl (forall_congr' fun _ => exists_congr fun _ => eq_comm)
  apply isCompact_iff_compactSpace.mp
  apply integral_compact.of_isClosed_subset _ (principal_subset good)
  rw [eq]
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_iInter fun i => cl.preimage (block_cont i))

variable {t q : ℕ} (h : InvertibleLevel ((t:O)^(q+1)))

def level (I : Type) : Level O I t q (principal I _ h) where
  val i := (blockMap i).comp (principal I _ h).subtype
  inj := by
    intro x y eq
    apply Subtype.ext
    exact Prod.ext (x.property.1.trans y.property.1.symm)
      (funext fun i => Units.ext (congrFun eq i))
  cont i := (block_cont i).comp continuous_subtype_val
  Y x i := O.subtype.mapMatrix (x.property.2 i).choose
  integral x i := ⟨_,rfl⟩
  formula x i := (x.property.2 i).choose_spec.trans (mapped_formula O t q _)

omit [IsTopologicalRing F] [T2Space F] [CompactSpace O] in
theorem disconnected [TotallyDisconnectedSpace F] :
    TotallyDisconnectedSpace (principal I _ h) := by
  have : TotallyDisconnectedSpace (Mat F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 3 → Fin 3 → F))
  rw [totallyDisconnectedSpace_iff]
  exact isTotallyDisconnected_of_image (continuous_pi (level h I).cont).continuousOn
    (level h I).inj (isTotallyDisconnected_of_totallyDisconnectedSpace _)

theorem orders {k : Type*} [Field k] (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun n : ℕ => (t:F)^n) atTop (𝓝 0))
    (N : OpenNormalSubgroup (principal I _ h)) :
    (Nat.card (principal I _ h ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0 := by
  have _ := compact (I := I) h
  exact (level h I).orders tk lim N

end
end ACSP.Picard.Sim
