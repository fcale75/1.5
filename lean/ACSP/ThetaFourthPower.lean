import ACSP.ThetaSquareOrbit
import ACSP.ThetaDerivedPairing

/-! A scalar in the derived group of intertwiners acts on the tensor
square by its square. A reversing symmetry on two copies therefore
bounds its order by four. No finite-dimensionality hypothesis is used. -/
namespace ACSP.Theta
open Module
noncomputable section
variable {M k Y : Type} [AddCommGroup M] [Field k] [AddCommGroup Y] [Module k Y]
    {W : M → Y ≃ₗ[k] Y} {a : M → M → kˣ} {L : Set M} {φ : Y}
open scoped TensorProduct

theorem fourth_power {G : Type} [Group G] {B : M × M →+ M × M}
    (b : ReversePhase (twoPhase a) (L ×ˢ L) B)
    (w : Law a W) (sep : Separates a L) (h : Fixed L W φ) (nz : φ ≠ 0) (cy : Cyclic W φ)
    (zero : (0 : M) ∈ L) (left : ∀ x, a 0 x = 1) (right : ∀ x, a x 0 = 1)
    (T : G →* Y ≃ₗ[k] Y) (s : G → M → M)
    (comm : ∀ g m, Prod.map (s g) (s g) (B m) = B (Prod.map (s g) (s g) m))
    (cov : ∀ g m x, T g (W m x) = W (s g m) (T g x))
    {g : G} (hg : g ∈ commutator G) (z : k) (scale : T g φ = z • φ) :
    z ^ 4 = 1 := by
  let D (u : G) := TensorProduct.congr (T u) (T u)
  have unit (x : Y ⊗[k] Y) : D 1 x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul v t => simp [D]
    | add x y hx hy => rw [map_add,hx,hy]
  have mul (u v : G) (x : Y ⊗[k] Y) : D (u*v) x = D u (D v x) := by
    induction x using TensorProduct.inductionOn with
    | tmul t r => simp [D]
    | add x y hx hy => rw [map_add,hx,hy,map_add,map_add]
  have compat (u : G) (m : M × M) (x : Y ⊗[k] Y) :
      D u (twoOp W m x) = twoOp W (Prod.map (s u) (s u) m) (D u x) := by
    induction x using TensorProduct.inductionOn with
    | tmul t r => simp [D,twoOp,cov]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  rw [show 4 = 2 * 2 from rfl,pow_mul]
  refine b.derived w.two (sep.two zero left right) h.two (two_nonzero w sep h nz cy)
    cy.two D unit mul (fun u => Prod.map (s u) (s u)) comm compat hg _ ?_
  simp only [D,TensorProduct.congr_tmul,scale,TensorProduct.smul_tmul',
    TensorProduct.tmul_smul,smul_smul,pow_two]

end
end ACSP.Theta
