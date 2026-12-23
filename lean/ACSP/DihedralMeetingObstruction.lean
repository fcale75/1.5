import ACSP.DihedralSubspaceKernel

/-! # The obstruction from an intersection of positive dimension -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.Trace Module Kernel Topology
noncomputable section
variable {E V : Type} [DivisionRing E] [StarRing E] [AddCommGroup V] [Module E V]
    (H : Form E V) (L J : Submodule E V)
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : H.group →* G) (U : OpenSubgroup G)
variable {F : Type} [Field F] [Algebra F E] (σ : F →+* ℝ)
    (κ : (p ρ U).ker →* ℤˣ)
local notation "K" => subspaceKernel H ρ U

def SummandSign : Prop :=
  ∀ L : Submodule E V, RationalSpace H σ L → ∃ x ∈ K L, κ x = -1

variable {C : Type} [Group C] [TopologicalSpace C]

def Distinguishes (r : ℕ) (χ : C →* ℤˣ) (S T : Subgroup C) : Prop :=
  ∃ (q : C →* DihedralGroup r) (a b : ZMod r), IsLocallyConstant q ∧
    Function.Surjective q ∧ (∀ x, slope (q x) = χ x) ∧ a ≠ b ∧
    q '' (S : Set C) = {1,.sr a} ∧ q '' (T : Set C) = {1,.sr b}

theorem no_quotient (r : ℕ) (summand : SummandSign H ρ U σ κ)
    (small : RationalSpace H σ (L ⊔ J)) :
    ¬ Distinguishes r κ (K L) (K J) := by
  obtain ⟨x,hx,neg⟩ := summand _ small
  rintro ⟨q,a,b,_,_,sign,ne,left,right⟩
  exact ne (common_sign q sign left right ⟨x,
    ⟨subspace_antitone H ρ U le_sup_left hx,subspace_antitone H ρ U le_sup_right hx⟩,neg⟩)

variable [FiniteDimensional E V] (B : QuaternionModel F E)
    {u : V} {a : F}

theorem only_disjoint (r : ℕ) (summand : SummandSign H ρ U σ κ)
    (defi : B.definite) (sig : QuaternionModel.Signature H σ u a)
    (size : 4 ≤ finrank E V) (l : finrank E L = 1) (j : finrank E J = 1)
    (q : Distinguishes r κ (K L) (K J)) : Separated H σ L J := by
  by_contra meet
  exact no_quotient H L J ρ U σ κ r summand
    (intersection_space B defi sig size l j meet) q

end
end ACSP.Arithmetic.Dihedral
