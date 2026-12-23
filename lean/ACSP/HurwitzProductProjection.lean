import ACSP.HurwitzIntegralOperators

/-! # Separating the p-component of the congruence quotient

Surjectivity onto the product supplies pure local lifts. The two
finite reductions come from different factors.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace Levels Kernel CentralRestriction ACSP.Hurwitz.Integral Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {p : ℕ} [Fact p.Prime] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    {E B : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}
    {A : CompactLevel L E}

structure ProductProjection (A : CompactLevel L E) (B : Type) [Group B] [TopologicalSpace B] where
  π : E →* CompactSp p × B
  ct : Continuous π
  onto : Function.Surjective π
  δ : B →* C₃
  residues : ∀ x, A.j x = (δ (π x).2,reduce p (π x).1)

namespace ProductProjection
variable (P : ProductProjection A B)

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space B] in
theorem kernel_le : P.π.ker ≤ A.U := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  rw [P.residues,MonoidHom.mem_ker.mp hx]
  exact Prod.ext (map_one _) (map_one _)

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space B] in
theorem pure (g : CompactSp p) :
    ∃ a, P.π a = (g,1) ∧ A.j a = (1,reduce p g) := by
  obtain ⟨a,ha⟩ := P.onto (g,1)
  exact ⟨a,ha,by rw [P.residues,ha]; exact Prod.ext (map_one _) rfl⟩

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space B] in
theorem principal (x : A.U) : reduce p (P.π x.val).1 = 1 := by
  have h : A.j x.val = 1 := MonoidHom.mem_ker.mp x.property
  rw [P.residues] at h
  exact congrArg Prod.snd h

omit [IsTopologicalGroup E] [CompactSpace E] [T2Space B] in
theorem commutator_limit : A.CommutatorLimit P.π p := by
  intro t
  obtain ⟨w,hw⟩ := A.onto (1,t)
  rw [P.residues] at hw
  let g := (P.π w).1
  have ht : reduce p g = t := congrArg Prod.snd hw
  obtain ⟨a,ha,hj⟩ := P.pure g
  refine ⟨a,by rw [hj,ht],?_⟩
  intro x
  let y := (P.π x.val).1
  have hk : reduce p (g⁻¹*y*g*y⁻¹) = 1 := by
    have hy : reduce p y = 1 := P.principal x
    simp [hy]
  have eq : P.π (a⁻¹*x.val*a*x.val⁻¹) = (g⁻¹*y*g*y⁻¹,1) := by
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,ha]
    apply Prod.ext
    · rfl
    simp
  rw [eq]
  have pair (z : CompactSp p) (n : ℕ) : ((z,1) : CompactSp p × B)^n = (z^n,1) :=
    (_root_.map_pow (MonoidHom.inl (CompactSp p) B) z n).symm
  simp only [pair]
  exact (principal_limit _ hk).prodMk_nhds tendsto_const_nhds

end ProductProjection

end
end ACSP.Hurwitz.Arithmetic
