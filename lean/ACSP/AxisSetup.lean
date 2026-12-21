import ACSP.TwoPrimePosition
import ACSP.SecondPlace

/-!
# The two sets of split places in the adelic group

Restriction uses the closure of the stabilizer of the last basis
vector, with its induced level. The rational line commutes with the
arithmetic completion of that stabilizer. For the adelic action
it suffices to check commutation on rational stabilizer elements.
-/
namespace ACSP.Arithmetic
open Topology Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision Kernel Picard
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TotallyDisconnectedSpace G] [T2Space G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {ρ : (B.hermitian d).group →* G}
    {U : OpenSubgroup G} {ℓ : ℕ} [Fact ℓ.Prime]

open Balls Sp.Line Filter
variable {T J : Type} [Group T] [TopologicalSpace T]
    {P : J → Type} [∀ r, NontriviallyNormedField (P r)] [∀ r, CharZero (P r)]
    [∀ r, ProperSpace (P r)] [∀ r, TotallyDisconnectedSpace (P r)]
    {L : ∀ r, Local (Coeff 2) T (P r)} {Δ : Subgroup T} {u : UnitarySetup ρ U 2}

structure AxisSetup (u : UnitarySetup ρ U 2)
    (L : ∀ r, Local (Coeff 2) T (P r)) (Δ : Subgroup T) where
  τ : T →* G
  ct : Continuous τ
  line : ∀ δ ∈ Δ, ∃ y : unitary D, ρ (B.axis d 2 y) = τ δ
  comm : ∀ y, ∀ g ∈ B.stabilizer d, Commute (τ y) (ρ g)
  i : (F →ₐ[ℚ] ℚ_[u.t]) → SL ℚ_[u.t] →* T
  first : ∀ l g, (u.S.split l).incl ((u.v l).axisSL d g) = τ (i l g)
  E : ∀ r, SecondPlace ρ (P r)
  de : ∀ l r h, (u.S.split l).proj ((E r).incl h) = 1
  ed : ∀ l r g, (E r).proj ((u.S.split l).incl g) = 1
  second : ∀ r g, (E r).incl ((L r).a g) = τ ((L r).i g)
  position : ∀ r, TwoPrimePosition u (E r).toFactor
  tests : ∀ l r, SplitTests Δ (i l) (L r).i (L r).ψ
    ((WeilInput.canonical u.params u.large).models.weil rfl _ ((u.v l).axis_pair d)).Ω
  central : ∀ r, Centrality (p ρ U).ker (p ρ U) (E r).incl.range
  centralH : ∀ r, Centrality (subρ ρ (B.stabilizer d) U).ker
    (subρ ρ (B.stabilizer d) U) (E r).perp.incl.range
  integral : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ r in cofinite,
    (∀ y ∈ (L r).d.O, (E r).incl ((L r).a (Line.n y)) ∈ V) ∧
    (E r).incl ((L r).a (weyl (P r))) ∈ V ∧
    (E r).incl (dilateOthers (-1 : (P r)ˣ)) ∈ V

namespace AxisSetup
variable (s : AxisSetup u L Δ)

omit [TotallyDisconnectedSpace G] in
include s in
theorem commute (y : T) (b : adelic ρ (B.stabilizer d)) :
    Commute (s.τ y) b.val := by
  have cl : IsClosed {z : adelic ρ (B.stabilizer d) | Commute (s.τ y) z.val} :=
    isClosed_eq (continuous_const.mul continuous_subtype_val)
      (continuous_subtype_val.mul continuous_const)
  exact (diagonal_dense ρ (B.stabilizer d)).induction_on b cl
    (fun g => s.comm y g.val g.property)

set_option maxHeartbeats 1500000 in
def perpendicular [CharZero D] (s : AxisSetup u L Δ)
    (cp : IsCompact (U : Set G)) (dense : DenseRange ρ)
    (h₁ : d 1 = 1) (h₂ : d 2 = 1) (norms : SumOfNorms D)
    (onto : Function.Surjective (p ρ U)) : Perpendicular u.first onto L Δ where
  H := subCompletion ρ (B.stabilizer d) U
  B := adelic ρ (B.stabilizer d)
  q := subρ ρ (B.stabilizer d) U
  surj := (subproperties ρ (B.stabilizer d) U cp).1
  φ := submap ρ (B.stabilizer d) U cp
  η := (adelic ρ (B.stabilizer d)).subtype
  ct := submap_continuous ρ (B.stabilizer d) U cp
  square := submap_projection ρ (B.stabilizer d) U cp
  τ := s.τ
  cτ := s.ct
  rational δ h := by
    obtain ⟨y,eq⟩ := s.line δ h
    exact ⟨j ρ U (B.axis d 2 y),eq,B.axis_completion d (j ρ U) _ (subj ρ (B.stabilizer d) U)
      (submap_continuous ρ (B.stabilizer d) U cp) (rational_dense _ _)
      (fun g => (submap_apply ρ (B.stabilizer d) U cp g).symm) y⟩
  π l := (u.v l).axisSL d
  axis l := (u.v l).axis_pair d
  i := s.i
  first := s.first
  E r := (s.E r).toFactor
  F r := (s.E r).perp
  ce r := (s.E r).partCt
  ei r := (s.E r).emb.continuous
  de := s.de
  ed := s.ed
  second := s.second
  near l r := (s.position r).near cp dense h₁ h₂ norms onto l
  tests := s.tests
  central := s.central
  centralH := s.centralH
  comm := s.commute
  incl r g := ((s.E r).at_perp g).symm
  integral := s.integral

end AxisSetup
end
end ACSP.Arithmetic
