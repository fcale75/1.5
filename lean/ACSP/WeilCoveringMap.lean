import ACSP.WeilTopologicalDouble
import Mathlib.Topology.Covering.Quotient

/-! The resulting group is Hausdorff and the projection is a
covering map in the topological sense. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P] 
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G]
set_option maxHeartbeats 1200000
variable 
    {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc
variable {p : G →* GroupSp I P} {T : G →* (Test E I P ≃ₗ[E] Test E I P)}

variable {ε : G} [TopologicalSpace G]

theorem WeilDouble.hausdorff (d : WeilDouble lc p T ε) (cp : Continuous p)
    (sm : ∀ y, IsLocallyConstant (fun g => T g y)) : T2Space G := by
  constructor
  intro g h ne
  by_cases e : p g = p h
  · have dif : ∃ x, T g x ≠ T h x := by
      by_contra! a
      exact ne (d.faithful g h e (LinearEquiv.ext a))
    obtain ⟨x,hx⟩ := dif
    refine ⟨_,_,(sm x).isOpen_fiber (T g x),(sm x).isOpen_fiber (T h x),rfl,rfl,?_⟩
    exact Set.disjoint_left.mpr fun _ a b => hx (Eq.trans (Eq.symm a) b)
  obtain ⟨U,W,hU,hV,a,b,dis⟩ := t2_separation e
  exact ⟨_,_,hU.preimage cp,hV.preimage cp,a,b,dis.preimage p⟩

theorem WeilDouble.covering [IsTopologicalGroup G] (d : WeilDouble lc p T ε)
    (c : Cover.DoubleCover p ε) (sm : ∀ y, IsLocallyConstant (fun g => T g y)) :
    IsCoveringMap p := by
  have := d.hausdorff lc c.continuous sm
  have fin : (p.ker : Set G).Finite := by
    apply ((Set.finite_singleton ε).insert 1).subset
    exact fun x hx => (d.kernel x).mp hx
  have q := c.isOpen.isQuotientMap c.continuous c.onto
  exact (q.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom fin.isDiscrete).isCoveringMap

end
end ACSP.Sp.Parameter
