import ACSP.WeilKernelSign
import ACSP.WeilSignedCharacter

/-! Removing a possible kernel of the simultaneous action gives
a nonsplit double cover, with central sign acting by minus one. -/
namespace ACSP.Sp.Parameter
open Matrix Weil Weil.LatticeTest IsLocalRing
noncomputable section
open Schwartz
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P] [CharZero P]
    {E : Type} [NormedField E] [IsUltrametricDist E]
    {O : Subring P} {φ : Test E I P}
local notation "R" => Hecke.integers E
local notation "V" => Test E I P
variable {G : Type} [Group G]
set_option maxHeartbeats 1200000
variable [CharZero E] [ProperSpace P]
    {χ : Multiplicative P →* (Hecke.integers E)ˣ}
    (lc : IsLocallyConstant (fun t : P => χ (.ofAdd t)))
local notation "ψ" => reduce_lc (algebraMap (R) E) lc
variable {p : G →* GroupSp I P} {T : G →* (Test E I P ≃ₗ[E] Test E I P)}

structure WeilDouble (p : G →* GroupSp I P) (T : G →* (V ≃ₗ[E] V))
    (ε : G) : Prop extends SignedAction lc p T where
  faithful : ∀ a b, p a = p b → T a = T b → a = b
  nontrivial : ε ≠ 1
  minus : ∀ f, T ε f = -f
  kernel : ∀ g, p g = 1 ↔ g = 1 ∨ g = ε
  nonsplit : ¬ ∃ s : GroupSp I P →* G, ∀ g, p (s g) = g

theorem SignedAction.double_of_faithful (h : SignedAction lc p T) (i : I)
    (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P)) (half : (2:P)⁻¹ ∈ O)
    (nt : ∃ x, χ (.ofAdd x) ≠ 1)
    (faith : ∀ a b, p a = p b → T a = T b → a = b) :
    ∃ ε : G, WeilDouble lc p T ε := by
  have no := h.no_section lc i ball op half nt
  have bad : ∃ ε : G, p ε = 1 ∧ ε ≠ 1 := by
    by_contra! only
    have inj : Function.Injective p := by
      intro a b e
      exact mul_inv_eq_one.mp (only (a*b⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel]))
    let e := MulEquiv.ofBijective p ⟨inj,h.onto⟩
    exact no ⟨e.symm.toMonoidHom,fun g => e.apply_symm_apply g⟩
  obtain ⟨ε,kε,nε⟩ := bad
  have A : Integral O := ⟨fun x => (ball x).mp,op⟩
  obtain ⟨f,bf⟩ := A.exists_ball E I
  have non (a : G) (ka : p a = 1) (ne : a ≠ 1) : ∀ x, T a x = -x :=
    (h.kernel_cases lc bf.one nt ka).resolve_left
      (fun e => ne (faith a 1 (ka.trans (map_one p).symm) (e.trans (map_one T).symm)))
  have minus := non ε kε nε
  refine ⟨ε,h,faith,nε,minus,fun g => ⟨fun hg => ?_,?_⟩,no⟩
  · by_cases e : g = 1
    · exact Or.inl e
    exact Or.inr (faith g ε (hg.trans kε.symm)
      (LinearEquiv.ext fun x => (non g hg e x).trans (minus x).symm))
  rintro (rfl|rfl)
  · exact map_one p
  exact kε

omit [CharZero E] [ProperSpace P] [CharZero P] in
theorem WeilDouble.central {ε : G} (d : WeilDouble lc p T ε) : ε ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  have e := (d.kernel ε).mpr (Or.inr rfl)
  apply d.faithful
  · rw [map_mul,map_mul,e,mul_one,one_mul]
  rw [map_mul,map_mul]
  apply LinearEquiv.ext
  intro y
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,d.minus,map_neg,d.minus]

end
end ACSP.Sp.Parameter
