import ACSP.DihedralPullRepresentation

/-! # The group action on the exact sequence at the origin -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix Inversion Arithmetic.Dihedral
noncomputable section
variable {D O C I k : Type} [DivisionRing D] [StarRing D] [Ring O] [StarRing O]
    [AddCommGroup C] [Fintype I] [DecidableEq I] {ι : OrderEmbedding O D} [Field k]
    {B : PicardAction ι I C}
local notation "Mat" => Matrix I I O

variable (P Q : PullbackSpaces B k) (L : C) (G : Type) [AddCommGroup G] [Module k G]

/-- P denotes ordinary first cohomology and Q that with the ideal of the origin.
G denotes the space of global sections of the chosen line bundle. -/
structure OriginSequence where
  ev : G →ₗ[k] k
  connect : k →ₗ[k] Q.space L
  forget : Q.space L →ₗ[k] P.space L
  before : connect.ker = ev.range
  middle : forget.ker = connect.range
  after : Function.Surjective forget
  fibre : ∀ (f : Mat) (h : B.pull f L = L) c, Q.pull f h (connect c) = connect c
  natural : ∀ (f : Mat) (h : B.pull f L = L) x,
    forget (Q.pull f h x) = P.pull f h (forget x)

namespace OriginSequence
variable {P Q L G} (S : OriginSequence P Q L G)

def evaluation (zero : ∀ x, S.ev x = 0) : Evaluation k (Q.space L) (P.space L) where
  ι := S.connect
  π := S.forget
  inj := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    have h : c ∈ S.connect.ker := LinearMap.mem_ker.mpr hc
    rw [S.before] at h
    obtain ⟨x,rfl⟩ := h
    exact zero x
  exact := S.middle
  surj := S.after

variable {R : Type} [Group R]
def action (zero : ∀ x, S.ev x = 0) (Δ : Subgroup R) (r : Δ →* Mat)
    (fix : ∀ g, B.pull (r g) L = L) : Action (S.evaluation zero) R where
  Δ := Δ
  middle := Q.representation r fix
  classes := P.representation r fix
  rigid g := S.fibre _ (fix g⁻¹)
  over g := S.natural _ (fix g⁻¹)

end OriginSequence
end
end ACSP.Hermitian.Form.UnitPair.Frame
