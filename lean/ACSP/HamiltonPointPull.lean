import ACSP.HamiltonTateQuotient
import ACSP.HamiltonOrderPull

/-! # Using the actual endomorphism on torsion in each pullback -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open Inversion Kernel Sp Sp.Parameter Matrix
variable {W : Type} [Ring W]

variable {S : Choices B d} {ρ : (B.hermitian d).group →* W} {O : Subring W}
    {k Z X : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup X]
    {T : TateLevels F I k Z X}

variable {N : Type} [AddCommGroup N] [Module k N] {E : Evaluation k N Z}
    (D₀ : PointAction T S ρ O)



namespace PointAction
variable (P : T.EvaluationPulls S E (domain O ρ)) (g : (domain O ρ)) (a : OddIndex)
    (e : (S.denominators (domain O ρ)).valid g a) (h : a.n • ρ g.val⁻¹ ∈ O)

structure Graph (D₀ : PointAction T S ρ O)
    (P : T.EvaluationPulls S E (domain O ρ)) (g : (domain O ρ)) (a : OddIndex)
    (e : (S.denominators (domain O ρ)).valid g a) (h : a.n • ρ g.val⁻¹ ∈ O) where
  graph : ∀ j, ThetaExtension.Symmetry.Pullback (T.level j).S (T.level (a*j)).S
  over : ∀ j x y, D₀.ev ⟨_,h⟩ ((T.torsion (a*j)).label y) = (T.torsion j).label x →
    (graph j).Over x.toMul y.toMul
  compatible : ∀ j u w, (u,w) ∈ (graph j).graph → ∀ z : (T.level j).space,
    P.onLevel e j ((T.level j).ρ u z) = (T.level (a*j)).ρ w (P.onLevel e j z)

def pull (A : D₀.Graph P g a e h) : T.Pullback S P g a e where
  h := D₀.ev ⟨_,h⟩
  tate v x := by
    exact (D₀.tate g.val⁻¹ a.n h v x).trans (by rw [map_inv,map_inv])
  graph := A.graph
  over := A.over
  compatible := A.compatible

theorem geometry (geo : ∀ g a e h, Nonempty (D₀.Graph P g a e h))
    (g : (domain O ρ)) (a : OddIndex) (e : (S.denominators (domain O ρ)).valid g a)
    (h : a.n • ρ g.val⁻¹ ∈ O) : Nonempty (T.Pullback S P g a e) :=
  ⟨D₀.pull P g a e h (geo g a e h).some⟩

end PointAction


end
end ACSP.Arithmetic.HamiltonSplit

