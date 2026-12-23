import ACSP.WeilDoubleExtension

/-! The joint image of the base and operator actions is the group
that acts faithfully on the symplectic space and test functions together. -/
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

theorem SignedAction.double_image [Group.IsPerfect G] (h : SignedAction lc p T) (i : I)
    (ball : ∀ x, x ∈ O ↔ ‖x‖ ≤ 1) (op : IsOpen (O : Set P)) (half : (2:P)⁻¹ ∈ O)
    (nt : ∃ x, χ (.ofAdd x) ≠ 1) :
    ∃ (H : Type) (_ : Group H) (q : H →* GroupSp I P)
      (π : H →* (V ≃ₗ[E] V)) (ε : H), Group.IsPerfect H ∧ WeilDouble lc q π ε := by
  let A := p.prod T
  let H := A.range
  let q : H →* GroupSp I P := (MonoidHom.fst _ _).comp H.subtype
  let π : H →* (V ≃ₗ[E] V) := (MonoidHom.snd _ _).comp H.subtype
  have faith : ∀ a b, q a = q b → π a = π b → a = b :=
    fun _ _ x y => Subtype.ext (Prod.ext x y)
  have act : SignedAction lc q π := by
    constructor
    · intro g
      obtain ⟨a,rfl⟩ := h.onto g
      exact ⟨A.rangeRestrict a,rfl⟩
    · rintro ⟨_,a,rfl⟩
      exact h.sign a
    · rintro ⟨_,a,rfl⟩
      exact h.covariance a
  obtain ⟨ε,d⟩ := act.double_of_faithful lc i ball op half nt faith
  exact ⟨H,inferInstance,q,π,ε,Group.IsPerfect.range A,d⟩

end
end ACSP.Sp.Parameter
