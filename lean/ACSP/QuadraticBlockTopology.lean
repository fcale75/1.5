import ACSP.QuadraticAdeleGroup

/-! # The topology in the two coefficients of a quadratic entry -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] (a : R)
local notation "Q" => QuadraticAlgebra R a 0
local notation "M" => Matrix (Fin 2) (Fin 2) R
local notation "B" => Mat (Matrix (Fin 2) (Fin 2) R)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra R a 0)

def coordinates (z : Q) := (z.re,z.im)

scoped instance coefficientTopology [TopologicalSpace R] :
    TopologicalSpace (QuadraticAlgebra R a 0) :=
  TopologicalSpace.induced (coordinates a) inferInstance

variable [TopologicalSpace R] [IsTopologicalRing R]
variable {X : Type} [TopologicalSpace X]

theorem continuous_block : Continuous (block a) := by
  have h : Continuous (coordinates a) := (Topology.IsInducing.induced _).continuous
  have u : Continuous (fun z : Q => z.re) := h.fst
  have v : Continuous (fun z : Q => z.im) := h.snd
  apply continuous_matrix
  intro j k
  fin_cases j <;> fin_cases k <;> simp only [block,RingHom.coe_mk,MonoidHom.coe_mk,
    OneHom.coe_mk] <;>
    first | exact u | exact v | exact continuous_const.mul v

omit [IsTopologicalRing R] in
theorem continuous_from_block (f : X → Q) (h : Continuous (fun x => block a (f x))) :
    Continuous f := by
  apply (Topology.IsInducing.induced (coordinates a)).continuous_iff.mpr
  exact (h.matrix_elem 0 0).prodMk (h.matrix_elem 1 0)

theorem continuous_blocks (f : X → Mat (Q)) :
    Continuous (fun x => (block a).mapMatrix (f x)) ↔ Continuous f := by
  constructor
  · exact fun h => continuous_matrix fun j k =>
      continuous_from_block a (fun x => f x j k) (h.matrix_elem j k)
  exact fun h => continuous_matrix fun j k => (continuous_block a).comp (h.matrix_elem j k)

theorem continuous_onGL (f : X → GL (Fin 3) (Q)) :
    Continuous (fun x => onGL a (f x)) ↔ Continuous f := by
  rw [Units.continuous_iff,Units.continuous_iff]
  exact and_congr (continuous_blocks a (fun x => (f x).val))
    (continuous_blocks a (fun x => ((f x)⁻¹).val))

end
end ACSP.Picard.Sim.Away.Quadratic
