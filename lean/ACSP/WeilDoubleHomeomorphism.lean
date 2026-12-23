import ACSP.WeilDoubleUnique
import ACSP.WeilTopologicalDouble

/-! Projection and the orbit of any single nonzero vector detect
the topology because the two lifts act by opposite signs. -/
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
variable {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc
variable {p : G →* GroupSp I P} {T : G →* (Test E I P ≃ₗ[E] Test E I P)}
variable {H : Type} [Group H] {q : H →* GroupSp I P}
    {U : H →* (Test E I P ≃ₗ[E] Test E I P)} {ε : G} {δ : H}

variable [TopologicalSpace G] [TopologicalSpace H] [CharZero E]

omit [TopologicalSpace G] in
theorem WeilDouble.distinguish (d : WeilDouble lc p T ε) (nz : φ ≠ 0)
    {a b : G} (proj : p a = p b) (eq : T a φ = T b φ) : a = b := by
  have ker : p (b⁻¹*a) = 1 := by rw [map_mul,map_inv,proj,inv_mul_cancel]
  rcases (d.kernel _).mp ker with h|h
  · exact (inv_mul_eq_one.mp h).symm
  have v : -φ = φ := by
    rw [← d.minus,← h,map_mul,LinearEquiv.mul_apply,eq,← LinearEquiv.mul_apply,
      ← map_mul,inv_mul_cancel,map_one]
    rfl
  have z : (2:E) • φ = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact v
  exact False.elim (nz ((smul_eq_zero.mp z).resolve_left two_ne_zero))

theorem WeilDouble.compare_continuous (e : WeilDouble lc q U δ)
    (cp : Continuous p) (oq : IsOpenMap q) (nz : φ ≠ 0)
    (sm : IsLocallyConstant (fun g => T g φ)) (sm' : IsLocallyConstant (fun h => U h φ))
    (f : G → H) (eq : ∀ g, p g = q (f g) ∧ T g = U (f g)) : Continuous f := by
  rw [continuous_def]
  intro W hw
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have op := oq _ (hw.inter (sm'.isOpen_fiber (T g φ)))
  have mem : p g ∈ q '' (W ∩ {h | U h φ = T g φ}) :=
    ⟨f g,⟨hg,by rw [(eq g).2]; rfl⟩,(eq g).1.symm⟩
  filter_upwards [(op.preimage cp).eventually_mem mem,sm.eventually_eq g] with x h a
  obtain ⟨y,⟨hy,hv⟩,py⟩ := h
  have same : y = f x := by
    apply e.distinguish lc nz (py.trans (eq x).1)
    change U y φ = T g φ at hv
    rw [← (eq x).2,hv]
    exact a.symm
  exact show f x ∈ W from same ▸ hy

theorem WeilDouble.canonical [Group.IsPerfect G] (d : WeilDouble lc p T ε)
    (e : WeilDouble lc q U δ) (nt : ∃ x, χ (.ofAdd x) ≠ 1) (one : φ.val 0 = 1)
    (c : Cover.DoubleCover p ε) (c' : Cover.DoubleCover q δ)
    (sm : ∀ x, IsLocallyConstant (fun g => T g x))
    (sm' : ∀ x, IsLocallyConstant (fun h => U h x)) :
    ∃! f : G ≃ₜ* H, f ε = δ ∧ ∀ g, p g = q (f g) ∧ T g = U (f g) := by
  obtain ⟨f,neg,hf⟩ := d.isomorphism lc e nt one
  have nz : φ ≠ 0 := fun h => zero_ne_one (h ▸ one)
  have ct := e.compare_continuous lc c.continuous c'.isOpen nz (sm φ) (sm' φ) f hf
  have inv := d.compare_continuous lc c'.continuous c.isOpen nz (sm' φ) (sm φ) f.symm
    (fun h => by
      have pair := hf (f.symm h)
      rw [f.apply_symm_apply] at pair
      exact ⟨pair.1.symm,pair.2.symm⟩)
  let j : G ≃ₜ* H := { f with continuous_toFun := ct, continuous_invFun := inv }
  refine ⟨j,⟨neg,hf⟩,fun u hu => ?_⟩
  apply DFunLike.ext
  intro g
  exact e.faithful _ _ ((hu.2 g).1.symm.trans (hf g).1) ((hu.2 g).2.symm.trans (hf g).2)

end
end ACSP.Sp.Parameter
