import ACSP.DepthCoordinatesGlobal

/-! # Weil coordinates at the original compact open level -/
namespace ACSP.Sp.Parameter.Depth
open Kernel Levels Arithmetic
noncomputable section
variable {S G k : Type} [Group S] [Group G] [Field k] [TopologicalSpace G]
    [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G} {W : Subgroup G}
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {t : P}
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
open Weil
variable [T2Space G] [CharZero P] [ProperSpace P] [CharP k 2] {ψ : P → kˣ}
    (A : Base O ψ) (D : Detection.Factor (GroupSp (Fin 3) P) G)
    (cp : IsCompact (U : Set G)) (dense : DenseRange δ)
    (surj : Function.Surjective (Arithmetic.p δ U))

local notation "ρ" => MonoidHom.comp (Kernel.adelic k surj (ker_inner (Arithmetic.p δ U))) D.incl

variable [IsAlgClosed k]
include cp dense in
theorem level_coordinates (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O)
    (ct : Continuous D.incl)
    (cent : Centrality (Arithmetic.p δ U).ker (Arithmetic.p δ U) D.incl.range)
    (rank : ∀ x (M : Shear.Mat P), M.IsSymm → Sp.freq A.add (ρ) M x → M.rank ≤ 1) :
    ∃ J : Type, Nonempty (Coordinates J (ρ) (A.action (0 : Fin 3))) := by
  let q := Arithmetic.p δ U
  have prop := properties δ U cp dense
  have : CompactSpace q.ker := isCompact_iff_compactSpace.mp
    (prop.2.2.isCompact_preimage (isCompact_singleton (x := (1 : G))))
  have : Group.IsPerfect (GroupSp (Fin 3) P) := Sp.perfect
  have sm (x : X (GroupOf δ U) q.ker k) : IsLocallyConstant (fun g => ρ g x) :=
    (smooth_adelic surj prop.2.1 (ker_inner q) x).comp_continuous ct
  have fix (x : X (GroupOf δ U) q.ker k) (h : ∀ g, ρ g x = x) : x = 0 :=
    D.no_fixed surj cent x h
  have : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  obtain ⟨r,ne,lim⟩ := Gauss.order A val
  have nz : (r:P) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ne (by rw [h,Nat.cast_zero]))
  have small := of_rank_bound (A.data val r nz lim) (ρ) r ne lim sm rank
  obtain ⟨c,n,cover⟩ := LocalPower.square_classes P
  let a : c → Pˣ := fun x => Units.mk0 x.val (n _ x.property)
  have reps (b : P) (h : b ≠ 0) : ∃ j t, t ≠ 0 ∧ b = (a j).val * t^2 := by
    obtain ⟨x,hx,t,nt,e⟩ := cover b h
    exact ⟨⟨x,hx⟩,t,nt,e⟩
  obtain ⟨m⟩ := A.embedding small fix reps
  exact ⟨_,⟨⟨fun i => a (m.parameter i),m.p,m.equiv,m.finite,m.detect⟩⟩⟩


end
end ACSP.Sp.Parameter.Depth
