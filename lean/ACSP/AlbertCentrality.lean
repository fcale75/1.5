import ACSP.AlbertB

/-! # From higher rank centrality to the congruence theorem for the Albert group -/
namespace ACSP.Arithmetic
open Module Topology Hermitian NumberField IsDedekindDomain Cayley Cayley.Double
open scoped Matrix Matrix.Norms.Elementwise NumberField.AdeleRing LocalAlbert
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  LocalAlbert.group
open Detection Kernel Hermitian.QuaternionModel AmbientPlane.LocalActions
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {F V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V) (d : Fˣ)
    (ξ : F →+* ℝ) (pos : ∀ ν : F →+* ℝ, ∀ x : V, x ≠ 0 → 0 < ν (M.norm x))

local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "S" => albert_scalar M
local notation "Γ" => automorphisms (weights d) S
local notation "T" => Composition.Tensor.completed M
local notation "b" => Module.finBasis F (space (weights d) S)
local notation "reg" => Composition.trace_regular (Fiber.anisotropic ξ pos)
local notation "ρ" => Fiber.diagonal T reg b
local notation "H" => LocalGroups.H (Fiber.groups T reg b)



theorem perfect_of_dense_projection {G Y U : Type} [Group G] [Group Y] [Group U]
    [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    (f : G →* Y) (dense : DenseRange f) (π : Y →* U) (onto : Function.Surjective π)
    (normal : CentralOrFull G) {x : U} (nc : x ∉ Subgroup.center U) :
    Group.IsPerfect G := by
  by_cases comm : ∀ a : G, a ∈ Subgroup.center G
  · have eq : (fun z : Y × Y => z.1 * z.2) = (fun z : Y × Y => z.2 * z.1) :=
      (dense.prodMap dense).equalizer (continuous_fst.mul continuous_snd)
        (continuous_snd.mul continuous_fst) (by
          funext z
          simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,← map_mul,
            Subgroup.mem_center_iff.mp (comm z.2) z.1])
    apply False.elim
    apply nc
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b',rfl⟩ := onto y
    rw [← map_mul,← map_mul]
    exact congrArg π (congrFun eq (b',a))
  push Not at comm
  obtain ⟨a,ha⟩ := comm
  exact normal.perfect ha

set_option maxHeartbeats 2200000 in
omit [IsTotallyReal F] in
theorem albert_perfect_of_normal (dim : finrank F V = 8) (dense : DenseRange ρ)
    (normal : CentralOrFull Γ) : Group.IsPerfect Γ := by
  obtain ⟨w,_,_,_,_,P,_,⟨W⟩⟩ := Fiber.auxiliary T d dim (Fiber.anisotropic ξ pos)
  let A := Fiber.groups T reg b
  let π := (A.factor w).proj
  have onto : Function.Surjective π := fun u => ⟨(A.factor w).incl u,(A.factor w).left u⟩
  exact perfect_of_dense_projection ρ dense π onto normal
      (axis_noncentral P.model W (T w).starLaw (Fiber.weight d w))

set_option maxHeartbeats 2200000 in
omit [IsTotallyReal F] in
theorem albert_inverted (dim : finrank F V = 8) (dense : DenseRange ρ)
    (normal : CentralOrFull Γ) (higher : ∀ z : Pl, HigherRankAt ρ z) :
    ∀ z : Pl, InvertedAt ρ z := by
  have := albert_perfect_of_normal M d ξ pos dim dense normal
  exact fun z => (higher z).inverted dense (Fiber.coordinates T reg b).second

end
end ACSP.Arithmetic
