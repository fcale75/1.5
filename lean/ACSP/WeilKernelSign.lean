import ACSP.WeilNoSection
import ACSP.WeilIsometry

/-! The kernel of a signed action contains an element acting as
minus the identity. A section would contradict the Gauss sum. -/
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

theorem SignedAction.no_section (h : SignedAction lc p T) (i : I)
    (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P)) (half : (2:P)⁻¹ ∈ O)
    (nt : ∃ x, χ (.ofAdd x) ≠ 1) :
    ¬ ∃ s : GroupSp I P →* G, ∀ g, p (s g) = g := by
  rintro ⟨s,e⟩
  have nz : ∃ x, reduce (algebraMap (R) E) χ (.ofAdd x) ≠ 1 := by
    obtain ⟨x,hx⟩ := nt
    exact ⟨x,fun r => hx (Units.ext (Subtype.ext (congrArg Units.val r)))⟩
  have cv : Covariant (ψ) (T.comp s) := by
    intro g v t
    apply LinearEquiv.ext
    intro f
    change T (s g) (S (ψ) v t f) = S (ψ) (act g v) t (T (s g) f)
    rw [h.covariance,e]
  exact two_ne_zero (cv.two_zero i ball op half nz)

omit [ProperSpace P] [CharZero P] [CharZero E] in
theorem SignedAction.kernel_cases (h : SignedAction lc p T) (one : φ.val 0 = 1)
    (nt : ∃ x, χ (.ofAdd x) ≠ 1) {g : G} (hg : p g = 1) :
    T g = 1 ∨ ∀ f, T g f = -f := by
  have nz : ∃ x, reduce (algebraMap (R) E) χ (.ofAdd x) ≠ 1 := by
    obtain ⟨x,hx⟩ := nt
    exact ⟨x,fun r => hx (Units.ext (Subtype.ext (congrArg Units.val r)))⟩
  obtain ⟨z,hz⟩ := scalar (ψ) nz (T g).toLinearMap
    (fun v t f => by rw [LinearEquiv.coe_coe,h.covariance,hg,act_one]) φ one
  have sc (f : V) : T g f = z • f := hz f
  have nφ : φ ≠ 0 := fun e => zero_ne_one (e ▸ one)
  rcases h.sign g hg φ with e|e
  · left
    have u := (smul_left_inj nφ).mp ((sc φ).symm.trans (e.trans (one_smul E φ).symm))
    exact LinearEquiv.ext fun f => (sc f).trans (by rw [u,one_smul]; rfl)
  right
  have u := (smul_left_inj nφ).mp ((sc φ).symm.trans (e.trans (neg_one_smul E φ).symm))
  exact fun f => (sc f).trans (by rw [u]; exact neg_one_smul E f)

end
end ACSP.Sp.Parameter
