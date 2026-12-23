import ACSP.DihedralStatements

/-! # The signed quotient on every integral model -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Module Kernel Topology
open NumberField IsDedekindDomain IntegralRows Principal
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {F E V : Type} [Field F] [NumberField F] [DivisionRing E] [StarRing E]
    [Algebra F E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {B : QuaternionModel F E} {H : Form E V}
    {σ : F →+* ℝ} {u : V} {a : F} {m : ℕ} (sig : Signature H σ u a)
    (norm : B.NormTheorem) (dim : 3 + m = finrank E V)
local notation "I" => Fin 3 ⊕ Fin m
local notation "d" => sig.diagonal m
local notation "δ" => isometryDiagonal sig norm dim
local notation "box" => standardBox B (Fin 3 ⊕ Fin m) (sig.diagonal m)

theorem CircleGenerator.same_sign {X Y : Type} [Group X] [Group Y] [TopologicalSpace Y]
    [MulDistribMulAction X Y] (c t : CircleGenerator X Y) : c.sign = t.sign := by
  apply MonoidHom.ext
  intro x
  exact congrArg CircleGenerator.unitOf (congrFun (t.unique c.f c.ne) x)

set_option maxHeartbeats 2300000 in
theorem models_of_geometry {r : ℕ} [Fact r.Prime]
    (h : Geometry H σ r (δ) (box).level) : Models H r (δ) (box).level := by
  obtain ⟨d₀,q,_⟩ := h
  intro A _ _ _ reg
  obtain ⟨e⟩ := model_kernel sig norm dim A reg
  let i := e.trans (kernelEquiv (δ) (box).level (box).level_compact)
  refine ⟨(q.pull i).infinite,⟨i⟩,?_⟩
  intro j t
  rw [t.same_sign d₀]
  exact q.pull j

end
end ACSP.Arithmetic.Dihedral
