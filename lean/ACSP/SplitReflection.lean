import ACSP.DirectFactor

/-!
# Two auxiliary split places for Proposition 4.1

The reflection has both signs on nonzero vectors at the first place.
At the second place the diagonal torus is allowed a symplectic
change of basis. In particular one can interchange the two vectors
of a pair on which the first eigenvalue expands.
-/
namespace ACSP
open Matrix Sp Kernel Filter Topology
open scoped Matrix
variable {P Q I : Type*} [Field P] [Field Q] [Fintype I] [DecidableEq I]

theorem Sp.noncentral_of_signs [CharZero P] {s : GroupSp I P} {x y : Vec I P}
    (nx : x ≠ 0) (ny : y ≠ 0) (fix : act s x = x) (neg : act s y = -y) :
    s ∉ Subgroup.center (GroupSp I P) := by
  intro c
  obtain ⟨g,h⟩ := move_between nx ny
  have e : y = -y := by
    calc
      y = act g (act s x) := by rw [fix,h]
      _ = act s y := by rw [← act_mul,Subgroup.mem_center_iff.mp c g,act_mul,h]
      _ = -y := neg
  apply ny
  apply (smul_eq_zero.mp (show (2:P) • y = 0 by
    rw [two_smul,← sub_neg_eq_add,← e,sub_self])).resolve_left two_ne_zero

namespace Detection
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {G E Γ : Type*} [Group G] [Group E] [Group Γ] [TopologicalSpace G]
    [TopologicalSpace E] [IsTopologicalGroup E] {j : Γ →* E} {p : E →* G}
    [TopologicalSpace Q] [IsTopologicalRing Q]
    {w : Factor (GroupSp I P) G} {v : Factor (GroupSp I Q) G} {s t : E}

structure SplitReflection (p : E →* G) (w : Factor (GroupSp I P) G)
    (v : Factor (GroupSp I Q) G) (s : E) : Prop where
  centralW : Centrality p.ker p w.incl.range
  centralV : Centrality p.ker p v.incl.range
  signs : ∃ x y : Vec I P, x ≠ 0 ∧ y ≠ 0 ∧ act (w.proj (p s)) x = x ∧ act (w.proj (p s)) y = -y
  ct : Continuous v.incl

structure SplitTorus (p : E →* G) (v : Factor (GroupSp I Q) G) (s t : E) : Prop where
  comm : Commute (p t) (p s)
  diag : ∃ (c : GroupSp I Q) (A : GL I Q) (a : I → Q),
    p t = v.incl (c * levi A * c⁻¹) ∧ A.val = diagonal a ∧
    (∀ i, a i = 1 ∨ Tendsto (fun n : ℕ => a i ^ n) atTop (𝓝 0)) ∧ ∃ i, a i ≠ 1

omit [IsTopologicalGroup E] [IsTopologicalRing Q] in
theorem SplitReflection.noncentral [CharZero P] (d : SplitReflection p w v s) :
    w.image (w.proj (p s)) ∉ Subgroup.center w.incl.range := by
  obtain ⟨_,_,nx,ny,fix,neg⟩ := d.signs
  exact (w.center_iff _).not.mpr (noncentral_of_signs nx ny fix neg)

omit [IsTopologicalGroup E] in
theorem SplitReflection.generates (d : SplitReflection p w v s) (a : SplitTorus p v s t) :
    ∃ h : v.incl.range, p t = h.val ∧ Subgroup.closure (contracted h) = ⊤ := by
  obtain ⟨c,A,b,eq,diag,powers,active⟩ := a.diag
  have ct : Continuous (MulAut.conj c) := by
    change Continuous (fun x => c * x * c⁻¹)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have gen := map_contracted (MulAut.conj c).toMonoidHom ct (MulAut.conj c).surjective
    (diagonal_contraction diag powers active)
  exact ⟨v.image (c * levi A * c⁻¹),eq,map_contracted v.incl.rangeRestrict
    (d.ct.subtype_mk _) v.incl.rangeRestrict_surjective gen⟩

variable [CharZero P] [CharZero Q] [Nonempty I] [TotallyDisconnectedSpace E]
    {L F B k : Type*} [Group L] [Group.IsPerfect L] [Group F] [Group B] [Field k]
    [TopologicalSpace F] [IsTopologicalGroup F]
    {φ : F →* E} {η : B →* G} {q : F →* B}

theorem SplitReflection.coordinate (d : SplitReflection p w v s) (a : SplitTorus p v s t)
    (dense : DenseRange j) (proper : IsProperMap p) (op : IsOpenMap p)
    (onto : Function.Surjective p) (K : Subgroup G) (cp : IsCompact (K : Set G))
    (D : OpenSubgroup G) (away : (w.incl.range : Set G) ⊆ D)
    (cont : Continuous φ) (square : ∀ b, p (φ b) = η (q b))
    (smallOnto : Function.Surjective q) (u : Factor L B)
    (geo : Geometry j p q φ η u s t D K)
    (x : X E p.ker k) (nz : x ≠ 0) :
    ∃ b : E, p b ∈ D ∧ restrictX k cont square (onX E p.ker k b x) ≠ 0 := by
  have : Group.IsPerfect (GroupSp I P) := Sp.perfect
  have : Group.IsPerfect (GroupSp I Q) := Sp.perfect
  have : IsSimpleGroup (GroupSp I P ⧸ Subgroup.center (GroupSp I P)) := Sp.simple
  have := w.normal
  have := v.normal
  have := Group.IsPerfect.range w.incl
  have := Group.IsPerfect.range v.incl
  have := w.simple
  obtain ⟨h,proj,gen⟩ := d.generates a
  obtain ⟨γ,mem,nz'⟩ := Detection.coordinate dense proper op onto d.centralW d.centralV
    s _ d.noncentral (w.conjugates (p s)) t h proj a.comm gen K cp D away
    cont square smallOnto u geo x nz
  exact ⟨j γ,mem,nz'⟩

end Detection
end ACSP
