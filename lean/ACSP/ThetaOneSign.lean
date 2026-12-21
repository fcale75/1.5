import ACSP.OddThetaAction

/-!
# Orthogonality from changing one sign

If a pullback inverts one point and fixes the other, their theta
commutator equals its inverse. Over a field of characteristic two
the commutator is therefore trivial.
-/
namespace ACSP.Inversion.OddLevel
noncomputable section
variable {k Z : Type} [Field k] [AddCommGroup Z] [Module k Z]
    {D : OddLevel k Z} {f : Z →ₗ[k] Z}

theorem Pull.equal_scalars (P : D.Pull D f) (nonzero : ∃ z : D.space, f z ≠ 0)
    {a b : kˣ} (h : (D.E.scalar a,D.E.scalar b) ∈ P.graph.graph) : a = b := by
  obtain ⟨z,nz⟩ := nonzero
  have eq := P.compatible _ _ h z
  rw [D.scalar,D.scalar,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,map_smul] at eq
  exact Units.ext (smul_left_injective k nz eq)

variable [IsAlgClosed k] [CharP k 2]
open ThetaExtension

theorem lift_inverse (D : OddLevel k Z) (x : D.K) :
    D.S.lift x⁻¹ = (D.S.lift x)⁻¹ :=
  (D.S.eq_lift (by rw [map_inv,D.S.projects]) (by rw [map_inv,D.S.symmetric])).symm


theorem Pull.one_sign (P : D.Pull D f) (nonzero : ∃ z : D.space, f z ≠ 0)
    {x y : D.K} (cm : x*y = y*x) (hx : P.graph.Over x x⁻¹) (hy : P.graph.Over y y) :
    D.Pairing x y 1 := by
  let g := D.S.lift x
  let h := D.S.lift y
  have gg : (g,g⁻¹) ∈ P.graph.graph := by
    have e := P.graph.lifts hx
    rwa [lift_inverse] at e
  have hh : (h,h) ∈ P.graph.graph := P.graph.lifts hy
  have proj : D.E.q (g*h) = D.E.q (h*g) := by
    simp only [map_mul,g,h,D.S.projects,cm]
  obtain ⟨a,eq⟩ := D.E.compare proj
  have rev : g⁻¹*h = D.E.scalar a⁻¹ * (h*g⁻¹) := by
    apply mul_right_cancel (b := g)
    rw [mul_assoc, mul_assoc (D.E.scalar a⁻¹),inv_mul_cancel_right,map_inv]
    apply mul_left_cancel (a := D.E.scalar a)
    rw [mul_inv_cancel_left,← mul_assoc,(D.E.central a _).eq,mul_assoc,← eq,inv_mul_cancel_left]
  have sc : (D.E.scalar a,D.E.scalar a⁻¹) ∈ P.graph.graph := by
    have m := P.graph.graph.mul_mem (P.graph.graph.mul_mem gg hh)
      (P.graph.graph.inv_mem (P.graph.graph.mul_mem hh gg))
    change (g*h*(h*g)⁻¹,g⁻¹*h*(h*g⁻¹)⁻¹) ∈ P.graph.graph at m
    rwa [eq,rev,mul_inv_cancel_right,mul_inv_cancel_right] at m
  have e := P.equal_scalars nonzero sc
  have one : a = 1 := Symmetry.square_injective (by rw [sq,one_pow]; exact mul_eq_one_iff_eq_inv.mpr e)
  rw [one,map_one,one_mul] at eq
  intro r s hr hs
  obtain ⟨b,rfl⟩ := D.E.compare (hr.trans (D.S.projects x).symm)
  obtain ⟨c,rfl⟩ := D.E.compare (hs.trans (D.S.projects y).symm)
  rw [map_one,one_mul]
  change D.E.scalar b * g * (D.E.scalar c * h) = D.E.scalar c * h * (D.E.scalar b * g)
  rw [(D.E.central c g).symm.mul_mul_mul_comm,(D.E.central b h).symm.mul_mul_mul_comm,
    (D.E.central b _).eq,eq]

end
end ACSP.Inversion.OddLevel
