import ACSP.DepthGlobal
import ACSP.LocalClassification
import ACSP.SquareClasses
import ACSP.Away

/-! # The global rank bound implies the hypotheses of the tower formula in three variables -/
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
    (A : Base O ψ) (D : Tower δ U (Fin 3) O)

def Tower.Low (D : Tower δ U (Fin 3) O) (A : Base O ψ) : Prop :=
  ∀ x M, M.IsSymm → Sp.freq A.add (D.globalAction k) M x → M.rank ≤ 1

variable [IsAlgClosed k]

theorem global_coordinates (val : ∀ a : P, a ∈ O ∨ a⁻¹ ∈ O)
    (ct : Continuous D.place.incl)
    (cent : Centrality (Arithmetic.p δ U).ker (Arithmetic.p δ U) D.place.incl.range)
    (rank : D.Low A) :
    ∃ J : Type, Nonempty (Coordinates J (D.globalAction k) (A.action (0 : Fin 3))) := by
  let q := Arithmetic.p δ U
  have prop := properties δ U D.compact D.dense
  have : CompactSpace q.ker := isCompact_iff_compactSpace.mp
    (prop.2.2.isCompact_preimage (isCompact_singleton (x := (1 : G))))
  have : Group.IsPerfect (GroupSp (Fin 3) P) := Sp.perfect
  have sm (x : X (GroupOf δ U) q.ker k) : IsLocallyConstant (fun g => D.globalAction k g x) :=
    (smooth_adelic D.whole_onto prop.2.1 (ker_inner q) x).comp_continuous ct
  have fix (x : X (GroupOf δ U) q.ker k) (h : ∀ g, D.globalAction k g x = x) : x = 0 :=
    D.place.no_fixed D.whole_onto cent x h
  have : CompactSpace O := isCompact_iff_compactSpace.mp A.integral.compact
  obtain ⟨r,ne,lim⟩ := Gauss.order A val
  have nz : (r:P) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => ne (by rw [h,Nat.cast_zero]))
  have small := of_rank_bound (A.data val r nz lim) (D.globalAction k) r ne lim sm rank
  obtain ⟨c,n,cover⟩ := LocalPower.square_classes P
  let a : c → Pˣ := fun x => Units.mk0 x.val (n _ x.property)
  have reps (b : P) (h : b ≠ 0) : ∃ j t, t ≠ 0 ∧ b = (a j).val * t^2 := by
    obtain ⟨x,hx,t,nt,e⟩ := cover b h
    exact ⟨⟨x,hx⟩,t,nt,e⟩
  obtain ⟨m⟩ := A.embedding small fix reps
  exact ⟨_,⟨⟨fun i => a (m.parameter i),m.p,m.equiv,m.finite,m.detect⟩⟩⟩

end
end ACSP.Sp.Parameter.Depth

namespace ACSP.Sp.Parameter.Depth
open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open Filter Topology Module
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "R" => v.adicCompletionIntegers F
variable {I : Type} [Fintype I] [DecidableEq I] {k : Type} [Field k] [CharP k 2]
    {ψ : v.adicCompletion F → kˣ} (A : Base (v.adicCompletionIntegers F).toSubring ψ)
    (i : I) {c π : (v.adicCompletion F)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
open Kernel Levels
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {δ : S →* G} {U : OpenSubgroup G}
    [Group.FG (Arithmetic.lattice δ U)] (D : Tower δ U I (v.adicCompletionIntegers F).toSubring)
local notation "Q₀" => Ideal.absNorm v.asIdeal ^ Fintype.card I
open Weil

omit [TotallyDisconnectedSpace G] [Group.FG (Arithmetic.lattice δ U)] in
theorem visible_of_coordinates {J : Type}
    (m : Coordinates J (D.globalAction k) (A.action i)) :
    Visible v A i (D.representation k) := by
  intro x move
  have ne : D.toGlobal k x ≠ 0 := fun zero => move (D.global_kernel x zero)
  obtain ⟨j,nz⟩ := m.detect _ ne
  refine ⟨m.parameter j,(m.p j).comp (D.toGlobal k),fun g y => ?_,nz⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,D.global_equivariant,m.equiv]

end
end ACSP.Sp.Parameter.Depth
