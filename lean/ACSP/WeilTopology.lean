import ACSP.WeilIntegralSign
import ACSP.OrbitCoverTopology
import ACSP.WeilOrbitContinuity
import ACSP.Cover
import ACSP.BorelShears

/-! The stabilizer of the basic vector maps onto a neighborhood of
the identity. This gives a smooth action on a topological cover. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P] [CharZero P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G] [Group.IsPerfect G]
set_option maxHeartbeats 1200000
variable [CharZero E] [CharP (ResidueField (Hecke.integers E)) 2]
    {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc

open Filter Topology

theorem Datum.cover_topology
    (D : Datum O (ψ) φ) (nt : ∃ x, reduce (residue (R)) χ (.ofAdd x) ≠ 1)
    (sol : ∃ a b : O, a^2 + b^2 = -1) (i : I)
    (p : G →* GroupSp I P) (T : G →* (V ≃ₗ[E] V))
    (e : GroupSp I P ≃* GroupSp I P) (ce : Continuous e)
    (cov : ∀ g v t f, T g (S (ψ) v t f) = S (ψ) (act (e (p g)) v) t (T g f))
    (onto : Function.Surjective p)
    (neg : ∃ ε, p ε = 1 ∧ ∀ f, T ε f = -f) :
    ∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ Continuous p ∧ IsOpenMap p ∧
      ∀ y, IsLocallyConstant (fun g => T g y) := by
  have : IsTopologicalGroup (GroupSp I P) := Sp.symplectic_topology
  let q := e.toMonoidHom.comp p
  refine Cover.orbit_topology p T φ ?_ ?_
  · intro τ cp h
    exact D.smooth_of_ball i q T cov (ce.comp cp) h
  have small : ∀ᶠ h in 𝓝 (1 : GroupSp I P), ∀ a b, (e h).val a b ∈ O := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    apply (((continuous_subtype_val.comp ce).matrix_elem a b).tendsto 1).eventually
    apply D.ball.near i
    change (e 1).val a b ∈ O
    rw [map_one]
    change (1 : Matrix (I ⊕ I) (I ⊕ I) P) a b ∈ O
    rw [Matrix.one_apply]
    split <;> simp
  obtain ⟨ε,ker,minus⟩ := neg
  filter_upwards [small] with h hh
  obtain ⟨g,rfl⟩ := onto h
  rcases D.integral_sign lc nt sol q T cov g hh with pos|neg
  · exact ⟨g,rfl,pos⟩
  exact ⟨ε*g,by rw [map_mul,ker,one_mul],by rw [map_mul,LinearEquiv.mul_apply,minus,neg,neg_neg]⟩

end
end ACSP.Sp.Parameter
