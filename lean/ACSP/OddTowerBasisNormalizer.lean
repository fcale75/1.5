import ACSP.OddTowerSimilitude
import ACSP.OddTowerAway

/-! # A change of basis leaves the multiplier of a normalizer unchanged -/
namespace ACSP.Sp.BasisChange
open Parameter.Depth Arithmetic
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} (b : BasisChange I P)
    {S G : Type} [Group S] [Group G] [TopologicalSpace G]
    {δ : S →* G} {U V : OpenSubgroup G}

theorem transport_normalizer (D : Tower δ U I O) (E : Tower δ V I O)
    (away : ∀ g, g ∈ E.B ↔ g ∈ D.B)
    (proj : ∀ g, E.place.proj g = b.conjugate.symm (D.place.proj g))
    {s : Pˣ} (n : D.Normalizer s) : Nonempty (E.Normalizer s) := by
  refine ⟨⟨n.rational,n.adelic,n.square,
    fun g => (away _).trans ((n.away g).trans (away g).symm),
    (b.T.trans n.M).trans b.T.symm,?_,?_⟩⟩
  · intro x y
    apply mul_left_cancel₀ b.s.ne_zero
    rw [← b.mult]
    change form (b.T (b.T.symm (n.M (b.T x)))) (b.T (b.T.symm (n.M (b.T y)))) = _
    rw [b.T.apply_symm_apply,b.T.apply_symm_apply,n.mult,b.mult,mul_left_comm]
  have act_eq (g : G) (x : Vec I P) :
      b.T (act (E.place.proj g) x) = act (D.place.proj g) (b.T x) := by
    rw [b.intertwines,proj,ContinuousMulEquiv.apply_symm_apply]
  intro g x
  apply b.T.injective
  rw [act_eq (n.adelic g)]
  change b.T (b.T.symm (n.M (b.T (act (E.place.proj g) x)))) =
    act _ (b.T (b.T.symm (n.M (b.T x))))
  rw [b.T.apply_symm_apply,b.T.apply_symm_apply,act_eq,n.local_action]

def place {ι : Type} {L : LocalGroups ι} (z : L.Place (GroupSp I P)) :
    L.Place (GroupSp I P) := ⟨z.v,b.conjugate.trans z.chart⟩

end
end ACSP.Sp.BasisChange
