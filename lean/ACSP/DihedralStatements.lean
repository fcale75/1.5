import ACSP.DihedralModelKernel

/-! # The two theorems on the congruence kernel, with the same sign -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Hermitian.QuaternionModel Module Kernel Topology
open NumberField IsDedekindDomain IntegralRows Principal
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {F E V : Type} [Field F] [DivisionRing E] [StarRing E]
    [Algebra F E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : Form E V) (σ : F →+* ℝ) (r : ℕ)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (ρ : H.group →* G) (U : OpenSubgroup G)

/-- Transport of the signed quotient along any identification of the kernel. -/
def Signed (C : Type) [Group C] [TopologicalSpace C] (r : ℕ) (χ : C →* ℤˣ) : Prop :=
  ∃ q : C →* Target r, Continuous q ∧ Function.Surjective q ∧ ∀ x, (q x).right = χ x

theorem Signed.pull {C T : Type} [Group C] [Group T] [TopologicalSpace C] [TopologicalSpace T]
    {r : ℕ} {χ : C →* ℤˣ} (h : Signed C r χ) (e : T ≃ₜ* C) :
    Signed T r (χ.comp e.toMonoidHom) := by
  obtain ⟨q,ct,sur,eq⟩ := h
  exact ⟨q.comp e.toMonoidHom,ct.comp e.continuous,sur.comp e.surjective,fun x => eq (e x)⟩

theorem Signed.infinite {C : Type} [Group C] [TopologicalSpace C] {r : ℕ} [Fact r.Prime]
    {χ : C →* ℤˣ} (h : Signed C r χ) : Infinite C := by
  obtain ⟨q,_,sur,_⟩ := h
  have := infinite_target r
  exact Infinite.of_surjective q sur

def Geometry : Prop :=
  ∃ d : CircleGenerator (GroupOf ρ U) (p ρ U).ker,
    Signed (p ρ U).ker r d.sign ∧
    (∀ L J, RationalSpace H σ L → RationalSpace H σ J → Separated H σ L J →
      Distinguishes r d.sign (subspaceKernel H ρ U L) (subspaceKernel H ρ U J)) ∧
    (∀ L J, RationalSpace H σ (L ⊔ J) →
      ¬ Distinguishes r d.sign (subspaceKernel H ρ U L) (subspaceKernel H ρ U J)) ∧
    (4 ≤ finrank E V → ∀ L J : Submodule E V, finrank E L = 1 → finrank E J = 1 →
      PositiveOn H σ L → PositiveOn H σ J →
      (Separated H σ L J ↔
        Distinguishes r d.sign (subspaceKernel H ρ U L) (subspaceKernel H ρ U J)))

def Models : Prop :=
  ∀ (A : Type) [CommRing A] [HopfAlgebra ℤ A] [Algebra.FiniteType ℤ A],
    AffineGroup.matrixModel A (definingAction H) →
      let C := AffineGroup.congruenceKernel A
      Infinite C ∧ Nonempty (C ≃ₜ* (p ρ U).ker) ∧
        ∀ (e : C ≃ₜ* (p ρ U).ker) (d : CircleGenerator (GroupOf ρ U) (p ρ U).ker),
          Signed C r (d.sign.comp e.toMonoidHom)

end
end ACSP.Arithmetic.Dihedral
