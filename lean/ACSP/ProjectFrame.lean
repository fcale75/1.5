import ACSP.RationalFrameMatrix
import ACSP.OmitPlaces
import ACSP.InducedLevel
import ACSP.SplitFamily

/-!
# Recovering the rational coordinates from the local subgroup

The projection in a symplectic basis determines the choice of
embedding of the quadratic field at each place. Omitting the
places over t is independent of that choice.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Picard Depth
noncomputable section

variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    {ρ : (B.hermitian d).group →* G}
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : SplitPlaces v G}

open Topology
open scoped Matrix
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "E" => QuadraticAlgebra F B.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition
variable (z : B.PlaneFrame d)
    {w : Factor (Split ℚ_[t] (F →ₐ[ℚ] ℚ_[t])) (adelic ρ (specialGroup z))}

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem FrameProjection.outside (frame : FrameProjection f z w)
    (basis : f.BasisAt z (adelic ρ (specialGroup z)).subtype w.incl)
    (inc : Continuous w.incl) (proj : Continuous w.proj) :
    ∃ j : w.proj.ker →* adelic (f.family.bundle.outside.comp ρ) (specialGroup z),
      IsClosedEmbedding j ∧ ∀ y, j (w.remainder (Arithmetic.diagonal ρ (specialGroup z) y)) =
        Arithmetic.diagonal (f.family.bundle.outside.comp ρ) (specialGroup z) y := by
  apply f.family.outside_embedding ρ (specialGroup z) w inc proj
  · obtain ⟨a,_,val⟩ := basis
    intro h
    refine ⟨a * (fun i => specialLevi (Fin 3) ℚ_[t] (h i)) * a⁻¹,?_⟩
    rw [map_mul f.family.product,map_mul f.family.product,map_inv]
    exact (val h).symm
  obtain ⟨a,_,read⟩ := frame
  intro y i
  have e := read (w.incl (w.proj y)) i
  rw [w.left,read y i] at e
  exact (mul_left_cancel (mul_right_cancel e)).symm

set_option maxHeartbeats 1000000 in
omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem FrameProjection.matrices (frame : FrameProjection f z w)
    (rat : ∀ i g, (f.split i).proj (ρ g) = (v i).rational d g) (i₀ : I) :
    ∃ (σ : I → E →+* ℚ_[t]) (C : I → GL (Fin 3) ℚ_[t]),
      (∀ i (x : F), σ i (algebraMap F E x) = (v i).σ x) ∧
      ∀ y, Sim.atSplit σ C (Sim.frameInclusion z y) =
        Sim.specialAt t I (w.proj (Arithmetic.diagonal ρ (specialGroup z) y)) := by
  obtain ⟨a,test,read⟩ := frame
  choose σ C extendsField mat using fun i => Sim.rational_conjugation z (v i) (a i) (test i)
  let d₀ := Arithmetic.diagonal ρ (specialGroup z)
  have e (i : I) (y : specialGroup z) :
      specialLevi (Fin 3) ℚ_[t] (w.proj (d₀ y) i) = (a i)⁻¹ * (v i).rational d y.val * a i := by
    rw [← rat]
    exact read (d₀ y) i
  have hit (i : I) (y : specialGroup z) := mat i y _ (e i y)
  refine ⟨σ,C,extendsField,fun y => Prod.ext ?_ (funext fun i => (hit i y).2)⟩
  change Units.map (algebraMap ℚ ℚ_[t]).toMonoidHom (Sim.frameInclusion z y).1 = 1
  rw [(hit i₀ y).1,map_one]

end
end ACSP.Arithmetic
