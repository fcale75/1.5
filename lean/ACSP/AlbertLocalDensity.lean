import ACSP.AlbertChartExtension
import ACSP.AlbertChartTopology
import ACSP.AlbertMatrixTopology
import ACSP.NormalSubgroups

/-! # Approximating all local conjugates of the first reflection -/
namespace ACSP.Cayley.Composition.Extension
open Filter Topology Module Matrix Double Double.Entries
noncomputable section

variable {F V K O : Type} [Field F] [NonAssocRing V] [Module F V] [StarRing V]
    [NontriviallyNormedField K] [CompleteSpace K] [NormedEntries O] [NormedSpace K O] [StarRing O]
    {M : Composition F V} {N : Composition K O} {σ : F →+* K} (e : Extension M N σ)
    {d : Fˣ} {b : Kˣ} (S : ScalarStar F V) (T : ScalarStar K O)
    (u : σ (d:F) = (b:K))
local notation "J" => space (weights d) S
local notation "L" => space (weights b) T
local notation "E" => e.mapSpace S T u
variable [CharZero F] [CharZero K] [Nontrivial V] [Nontrivial O]
    [IsScalarTower F V V] [SMulCommClass F V V] [IsScalarTower K O O] [SMulCommClass K O O]
    [FiniteDimensional F V] [FiniteDimensional K O] (dim : finrank F V = finrank K O) (nd : M.Nondegenerate)
local notation "G" => automorphisms (weights d) S
local notation "H" => automorphisms (weights b) T


open scoped LocalAlbert
attribute [local instance] LocalAlbert.group
open Coordinates
variable (eight : finrank F V = 8) (ani : ∀ v : V, v ≠ 0 → M.norm v ≠ 0)
    (dense : DenseRange e.ι)
local notation "ρ" => e.automorphism S T u dim nd

set_option maxHeartbeats 1200000 in
include eight ani dense in
theorem approximate_reflection (g : H) :
    g * reflection b T * g⁻¹ ∈ closure (Set.range ρ) := by
  obtain ⟨i,x,real,nz,eq⟩ := moved_chart N g
  let p := fun y => projector N (weights b) (realAt N i y)
  let f := fun y => fun z : L => symmetry (p y) z.val
  let r := fun h : H => fun z : L => (h.val z).val
  have rc : ContinuousAt (realAt N i) x := (realAt_cont N i).continuousAt
  have cf : ContinuousAt f x := by
    apply continuousAt_pi.mpr
    intro z
    have h := symmetry_cont N (weights b) (x := realAt N i x) (by rwa [real]) z.val
    exact h.comp rc
  have value : r (g * reflection b T * g⁻¹) = f x := by
    funext z
    unfold r f p
    rw [conjugate_axis (reflection_axis b T),real,eq]
  have top : IsInducing r := LocalAlbert.induced
  rw [top.closure_eq_preimage_closure_image,Set.mem_preimage,value]
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have len : ∀ᶠ y in 𝓝 x, columnLength N (weights b) (realAt N i y) ≠ 0 :=
    ((length_cont N (weights b)).continuousAt.comp rc).eventually_ne
      (by simp only [Function.comp_apply,real,nz,ne_eq,not_false_eq_true])
  have dr : DenseRange e.column := DenseRange.piMap (f := fun _ : Fin 3 => e.ι) fun _ => dense
  obtain ⟨_,⟨hv,hy⟩,y,rfl⟩ := mem_closure_iff_nhds.mp (dr x) _
    (inter_mem (cf hU) len)
  have len' : columnLength M (weights d) (realAt M i y) ≠ 0 := by
    apply (map_ne_zero σ).mp
    rwa [length_map e u,column_real]
  obtain ⟨a,ha⟩ := chart_symmetry M S eight ani i (realAt_entry M i y) len'
  refine ⟨f (e.column y),hv,ρ a,⟨a,rfl⟩,?_⟩
  funext z
  unfold r f p
  rw [e.chart_map S T u dim nd _ ha,e.column_real]

include eight ani dense in
theorem local_density (normal : CentralOrFull H) (nc : reflection b T ∉ Subgroup.center H) :
    DenseRange ρ := by
  let R := (ρ).range.topologicalClosure
  have h : reflection b T ∈ R.normalCore :=
    fun g => e.approximate_reflection S T u dim nd eight ani dense g
  rcases normal R.normalCore inferInstance with le|full
  · exact (nc (le h)).elim
  intro g
  exact R.normalCore_le (show g ∈ R.normalCore by rw [full]; trivial)

end
end ACSP.Cayley.Composition.Extension
