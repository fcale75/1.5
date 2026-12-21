import ACSP.SimResidue
import ACSP.PicardTower

/-!
# The local part of the unitary tower at a completely split prime

All groups, levels, inclusions and torus elements are specified here.
The determinant-one inclusion is in bases adapted to the chosen
character. A different choice of bases changes the adelic inclusion.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Filter Topology
open scoped Matrix
noncomputable section
variable (t : ℕ) [Fact t.Prime] (I : Type) (q : ℕ)

theorem invertible : InvertibleLevel ((t:PadicInt.subring t)^(q+1)) := by
  intro X
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply residue_unit
  let r : PadicInt.subring t →+* ZMod t := PadicInt.toZMod
  change r (1 + (t:PadicInt.subring t)^(q+1) • X).det ≠ 0
  have z : r ((t:PadicInt.subring t)^(q+1)) = 0 := by
    rw [map_pow,map_natCast,ZMod.natCast_self,zero_pow (Nat.succ_ne_zero _)]
  rw [RingHom.map_det,reduces_to_one r z,det_one]
  exact one_ne_zero

abbrev P := Sim.principal I _ (invertible t q)
abbrev D := blocks I _ (invertible t q)
abbrev J := Standard (PadicInt.subring t) I t (2*q)
abbrev M := standard (PadicInt.subring t) I t (2*q)
abbrev K := Set.range (integral (I := I) (PadicInt.subring t))

def inclusion : J t I q →* GroupAt ℚ_[t] I where
  toFun h := (1,fun i => SpecialLinearGroup.toGL
    (SpecialLinearGroup.map (PadicInt.subring t).subtype (h i).val))
  map_one' := by
    refine Prod.ext rfl (funext fun i => ?_)
    change SpecialLinearGroup.toGL (SpecialLinearGroup.map _ 1) = 1
    rw [map_one,map_one]
  map_mul' x y := by
    refine Prod.ext (one_mul _).symm (funext fun i => ?_)
    change SpecialLinearGroup.toGL (SpecialLinearGroup.map _ ((x i).val * (y i).val)) = _
    rw [map_mul,map_mul]
    rfl

theorem included : Inclusion (D t I q) (M t I q) (inclusion t I q) :=
  fun _ => ⟨rfl,fun _ => rfl⟩

theorem near_zero : (PadicInt.subring t : Set ℚ_[t]) ∈ 𝓝 0 := by
  apply mem_of_superset (Metric.closedBall_mem_nhds _ (one_pos : (0:ℝ) < 1))
  intro x hx
  change ‖x‖ ≤ 1
  simpa only [Metric.mem_closedBall,dist_zero_right] using hx

theorem data [Finite I] :
    SplitData (D t I q) (upper ℚ_[t] I) diag (K t I) (direction (t := t) ℚ_[t] q) := by
  let _ : CompactSpace (PadicInt.subring t) := PadicInt.compactSpace t
  have nz : ((t:PadicInt.subring t)^(q+1)).val ≠ 0 := by
    rw [Subring.coe_pow,Subring.coe_natCast]
    exact pow_ne_zero _ (padic_nz t)
  exact ⟨unipotent (invertible t q),
    contract (primeUnit t) (padic_lim t) _ nz (near_zero t),normalizes,diag_cont,
    generators t I,integral_compact,decomposition padic_valuation,
    integral_blocks (invertible t q),above (invertible t q),along (invertible t q)⟩

end
end ACSP.Picard.Sim
