import ACSP.UpperUnits
import ACSP.StandardLevel
import ACSP.RegularSeries

/-!
# The split local group for the unitary surface

At a completely split rational prime the multiplier is a single field
unit. There is a general linear factor for each place of the real field.
The whole multiplier is put into the torus in Iwasawa decomposition.
-/
namespace ACSP.Picard.Sim
open Matrix
open scoped Matrix
noncomputable section
variable {F I : Type} [Field F] {O : Subring F}

abbrev GroupAt (F I : Type) [Field F] := Fˣ × (I → GL (Fin 3) F)
abbrev Torus (F I : Type) [Field F] := Fˣ × (I → Fin 3 → Fˣ)

def diag : Torus F I →* GroupAt F I where
  toFun t := (t.1,fun i => diagGL (t.2 i))
  map_one' := Prod.ext rfl (funext fun _ => map_one diagGL)
  map_mul' _ _ := Prod.ext rfl (funext fun _ => map_mul diagGL _ _)

def upper (F I : Type) [Field F] : Subgroup (GroupAt F I) :=
  (⊥ : Subgroup Fˣ).prod (Subgroup.pi Set.univ (fun _ => upperOnes (Fin 3) F))

theorem mem_upper {x : GroupAt F I} :
    x ∈ upper F I ↔ x.1 = 1 ∧ ∀ i, x.2 i ∈ upperOnes (Fin 3) F := by
  exact ⟨fun h => ⟨h.1,fun i => h.2 i trivial⟩,fun h => ⟨h.1,fun i _ => h.2 i⟩⟩

theorem normalizes (t : Torus F I) (g : GroupAt F I) (h : g ∈ upper F I) :
    diag t * g * (diag t)⁻¹ ∈ upper F I := by
  obtain ⟨one,u⟩ := mem_upper.mp h
  exact mem_upper.mpr ⟨by simp [one],fun i => upper_normal (t.2 i) (u i)⟩

def integral (O : Subring F) (C : I → GL (Fin 3) O) : GroupAt F I :=
  (1,fun i => GeneralLinearGroup.map O.subtype (C i))

theorem decomposition (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O) :
    Iwasawa (upper F I) diag (Set.range (integral (I := I) O)) := by
  intro g
  choose u hu d C eq using fun i => local_iwasawa val (g.2 i)
  refine ⟨(1,u),mem_upper.mpr ⟨rfl,hu⟩,(g.1,d),integral O C,⟨C,rfl⟩,?_⟩
  exact Prod.ext (by simp [integral,diag]) (funext eq)

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

omit [T2Space F] in
theorem diag_cont : Continuous (diag (I := I) (F := F)) := by
  apply Continuous.prodMk continuous_fst
  apply continuous_pi
  intro i
  have c (a : Fin 3) : Continuous (fun t : Torus F I => t.2 i a) :=
    (continuous_apply a).comp ((continuous_apply i).comp continuous_snd)
  apply Units.continuous_iff.mpr
  exact ⟨(continuous_pi fun a => Units.continuous_val.comp (c a)).matrix_diagonal,
    (continuous_pi fun a => Units.continuous_val.comp (c a).inv).matrix_diagonal⟩

omit [T2Space F] [IsTopologicalRing F] in
theorem integral_cont : Continuous (integral (I := I) O) := by
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro i
  have c : Continuous (GeneralLinearGroup.map (n := Fin 3) O.subtype) := by
    apply Units.continuous_map
    exact continuous_id.matrix_map continuous_subtype_val
  exact c.comp (continuous_apply i)

theorem integral_compact [CompactSpace O] :
    IsCompact (Set.range (integral (I := I) O)) := by
  have : CompactSpace (Matrix (Fin 3) (Fin 3) O) :=
    inferInstanceAs (CompactSpace (Fin 3 → Fin 3 → O))
  exact isCompact_range integral_cont

end
end ACSP.Picard.Sim
