import ACSP.LocalAdditiveCharacter
import ACSP.LocalClassification
import ACSP.RecurrentBall
import ACSP.ConductorExists

/-!
# The local data at a second odd place

Given a compact valuation ring and the two maps from SL₂, construct
the character, the contracting integer and the conductor data used
for the one-variable ball.
-/
namespace ACSP.Balls.Local
open Sp Sp.Parameter Sp.Line Filter Topology
noncomputable section
variable {P k T : Type} [NontriviallyNormedField P] [CharZero P] [ProperSpace P]
    [TotallyDisconnectedSpace P] [Group T] {O : Subring P} [CompactSpace O]

omit [CharZero P] [ProperSpace P] [TotallyDisconnectedSpace P] in
theorem integral (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O) : Integral O := by
  have cp : IsCompact (O : Set P) := isCompact_iff_compactSpace.mpr inferInstance
  constructor
  · obtain ⟨C,bound⟩ := cp.exists_bound_of_continuousOn (continuous_id (X := P)).continuousOn
    intro x hx
    by_contra! big
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt big).eventually
      (eventually_gt_atTop C)).exists
    exact hn.not_ge (by simpa only [id_eq,norm_pow] using bound _ (O.pow_mem hx n))
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have lim : Tendsto (fun y => y-x) (𝓝 x) (𝓝 (0:P)) := by
    simpa using (show Tendsto (fun y : P => y) (𝓝 x) (𝓝 x) from tendsto_id).sub
      (show Tendsto (fun _ : P => x) (𝓝 x) (𝓝 x) from tendsto_const_nhds)
  filter_upwards [lim (Picard.integral_near_zero val)] with y hy
  exact (sub_add_cancel y x) ▸ O.add_mem (show y-x ∈ O from hy) hx

theorem from_axis (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    (val : ∀ x : P, x ∈ O ∨ x⁻¹ ∈ O) (half : (2:P)⁻¹ ∈ O)
    (i : SL P →* T) (a : SL P →* GroupSp (Fin 3) P) (axis : ActsOnPair 2 a) :
    ∃ L : Local k T P, L.d.O = O ∧ L.i = i ∧ L.a = a := by
  have I := integral val
  obtain ⟨ψ,A⟩ := Gauss.exists_base k I val half
  obtain ⟨q,ne,lim⟩ := Gauss.order A val
  have nz : (q:P) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ne (by rw [h,Nat.cast_zero]))
  let L : Local k T P := {
    ψ := ψ
    d := A.data val q nz lim
    ring := Gauss.local_ring val
    cl := ⟨I.compact.isClosed,I.isOpen⟩
    triv := A.trivial
    half := half
    m := q
    nonzero := ne
    lim := lim
    i := i
    a := a
    axis := axis }
  exact ⟨L,rfl,rfl,rfl⟩

end
end ACSP.Balls.Local
