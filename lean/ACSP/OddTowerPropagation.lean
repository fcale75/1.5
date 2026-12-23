import ACSP.OddTowerUnary
import ACSP.OddTowerProjection

/-! # Rank at a prescribed second place for any number of auxiliary places

For each possible first place select the compact family of binary shears
from its test. Project once to the common eigenspace. This subspace is
stable at all first places, so the selection lemma retains a nonzero
vector satisfying the test at whichever first place occurs. -/
namespace ACSP.Sp.Line.Perpendicular
open Balls Jacobi Matrix Filter Topology OddDivision Detection ClassSet Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {G A T J : Type} [Group G] [TopologicalSpace G] [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {p : A →* G}
    [Group T] [TopologicalSpace T]
    {P : J → Type} [∀ r, NontriviallyNormedField (P r)] [∀ r, CharZero (P r)]
    [∀ r, ProperSpace (P r)] [∀ r, TotallyDisconnectedSpace (P r)]
    {L : ∀ r, Local (Coeff 2) T (P r)} {Δ : Subgroup T}
    {a : FirstPlace p 2} {onto : Function.Surjective p} [CompactSpace p.ker]
    (b : Perpendicular a onto L Δ)
local notation "act" => Kernel.adelic (Coeff 2) onto (ker_inner p)


open Shear
set_option maxHeartbeats 2400000

theorem prescribed_rank (op : IsOpenMap p) (ex : a.Excludes onto) (r : J) :
    ∀ x M, M.IsSymm → freq (L r).d.add ((act).comp (b.E r).incl) M x → M.rank ≤ 1 := by
  intro x M sym occ
  by_contra! high
  let σ := (act).comp (b.E r).incl
  have sm (y) : IsLocallyConstant (fun g => σ g y) :=
    (smooth_adelic onto op (ker_inner p) y).comp_continuous (b.ei r)
  obtain ⟨U,c,d,e,nc,nd,eq⟩ := diagonalize_last M sym high
  have hit := Sp.transport (L r).d.add σ occ U
  rw [eq] at hit
  choose s u K ns lim cp good using fun l => b.tests l r c d nc nd
  obtain ⟨v,nv,hv⟩ := project_binary_family (L r).d.add σ sm (L r).d.lc
    (L r).m (L r).nonzero (L r).lim hit K cp s
  let Z : Submodule (Coeff 2) (X A p.ker (Coeff 2)) := {
    carrier := {y | ∀ l, ∀ X ∈ K l, σ (limitShear (s l) X) y =
      ((L r).ψ (s l * trace (dual c d * X)) : Coeff 2) • y}
    zero_mem' := by intro _ _ _; simp
    add_mem' := by
      intro y z hy hz l X hX
      rw [map_add,hy l X hX,hz l X hX,smul_add]
    smul_mem' := by
      intro t y hy l X hX
      rw [map_smul,hy l X hX,smul_comm] }
  have inv (i) (g) (y) (hy : y ∈ Z) : (act) ((a.D i).incl g) y ∈ Z := by
    intro l X hX
    have comm : Commute (σ (limitShear (s l) X)) ((act) ((a.D i).incl g)) :=
      (((a.D i).apart g _ (b.de i r _)).map (act)).symm
    rw [← LinearEquiv.mul_apply,comm.eq,LinearEquiv.mul_apply,hy l X hX,map_smul]
  obtain ⟨l,W,st,⟨y,ny,hy⟩,models⟩ := b.unary_meeting op ex Z inv v nv hv
  let μ := restrict (act) W st
  have sm' := smooth_adelic onto op (ker_inner p) (k := Coeff 2)
  have det := detect_two (D := a.D l) (E := b.E r) (π := b.π l) (τ := b.τ) (i := b.i l)
    st sm' (a.cd l) (b.ce r) (b.de l r) (b.ed l r) (b.first l) (b.near l r)
  have eig (X) (hx : X ∈ K l) : (μ.comp (b.E r).incl) (limitShear (s l) X) y =
      ((L r).ψ (s l * trace (dual c d * X)) : Coeff 2) • y := Subtype.ext (hy l X hx)
  have deep := deep_trace (μ.comp (b.E r).incl) (smooth_restriction st _ sm)
    (L r).axis (ns l) (lim l) (cp l) ny eig
  obtain ⟨_,⟨z,nz,hz⟩,_,_,_,_,_,ker,other,unary⟩ := (deep.and (good l)).exists
  refine nz (trace_zero models det
    (smooth_restriction st _ (fun y => (sm' y).comp_continuous b.cτ)) ?_
    (fun g h => ((a.D l).apart g _ (b.de l r h)).map μ)
    (fun g => congrArg μ (b.second r g)) ker other unary hz)
  intro δ h w
  obtain ⟨t,ht,comm⟩ := b.rational δ h
  change restrictX (Coeff 2) b.ct b.square ((act) (b.τ δ) w.val) = _
  rw [← ht]
  exact rational_fixed onto b.ct b.square t comm w.val

end
end ACSP.Sp.Line.Perpendicular
