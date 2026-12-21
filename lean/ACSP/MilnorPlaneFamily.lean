import ACSP.MilnorSixUnits

/-! # The split plane over the finite adeles -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v

open Matrix Sp Sp.Parameter IsUltrametricDist
attribute [local instance] Sp.symplectic_topology Sp.symplectic_second
local notation "Plane" v:max => GroupSp (Fin 1) (Kᵥ v)
local notation "Oᵥ" v:max => ValuationSubring.toSubring (HeightOneSpectrum.adicCompletionIntegers F v)
variable {v : HeightOneSpectrum (𝓞 F)}


theorem plane_compact (v : Pl) : IsCompact (planeLevel v : Set (Plane v)) :=
  integralLevel_compact (Oᵥ v) (Valued.isOpen_integer _)
    (isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v))

def planeGroups (F : Type) [Field F] [NumberField F] : LocalGroups (HeightOneSpectrum (𝓞 F)) where
  G v := GroupSp (Fin 1) (v.adicCompletion F)
  K v := planeLevel v
  compact v := isCompact_iff_compactSpace.mp (plane_compact v)
  td v := by
    have : TotallyDisconnectedSpace (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (v.adicCompletion F)) :=
      inferInstanceAs (TotallyDisconnectedSpace ((Fin 1 ⊕ Fin 1) → (Fin 1 ⊕ Fin 1) → v.adicCompletion F))
    infer_instance
  sc v := by
    have := (plane_compact v).locallyCompactSpace_of_mem_nhds_of_group
      ((planeLevel v).isOpen.mem_nhds (planeLevel v).one_mem)
    infer_instance

def plane_open_data : OpenData (M := planeGroups F) (fun v => planeLaw (Kᵥ v)) where
  U v := cell (Kᵥ v)
  op _ := open_cell
  many _ := six_cell
  regular _ := plane_regular
  integral := by
    filter_upwards [separate_seven (F := F)] with v sep
    exact ⟨unitCell v,unitCell_open,unitCell_sub,(fun _ h => h.1),six_unitCell sep,
      fun _ a _ b e => unit_cell_symbol a b e⟩

theorem adelic_plane : ∃ P : LocalFamily (planeGroups F), ∀ v, P.torus v (MonoidHom.id _) := by
  obtain ⟨P,h⟩ := (plane_open_data (F := F)).sections (fun _ => symplectic_second)
  refine ⟨P,fun v => ?_⟩
  obtain ⟨b,hb,e⟩ := h v
  exact P.torus_of_law v _ b hb e

theorem adelic_plane_detected : ∃ D : Kernel.LocalDouble (planeGroups F),
    ∀ v, D.planeSymbol v (MonoidHom.id _) := by
  obtain ⟨P,h⟩ := adelic_plane (F := F)
  have sc : ∀ v, SecondCountableTopology ((planeGroups F).G v) := fun _ => symplectic_second
  exact ⟨P.push sc,fun v => P.plane_formula sc v _ (h v)⟩


end
end ACSP.Milnor
