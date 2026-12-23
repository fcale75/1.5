import ACSP.DihedralFunctional
import ACSP.ClosureCoordinates

/-! # Recovering the original adelic entries from the rational matrix -/
namespace ACSP.Arithmetic.Dihedral
open NumberField IsDedekindDomain Topology Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing TensorProduct
noncomputable section

open Picard.Sim.Away.Quadratic
variable {F I J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]
    (L : (J → ℚ) →+ (I → F))
set_option maxHeartbeats 900000

def recoverEntries (z : J → 𝔸ᶠ[ℚ]) (i : I) : 𝔸ᶠ[F] :=
  ∑ j, adelicScalar F (z j) * algebraMap F 𝔸ᶠ[F] (L (Pi.single j 1) i)

theorem recoverEntries_continuous : Continuous (recoverEntries L) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    ((adelicScalar_continuous F).comp (continuous_apply j)).mul continuous_const

theorem scalar_diagonal (x : ℚ) :
    adelicScalar F (algebraMap ℚ 𝔸ᶠ[ℚ] x) = algebraMap F 𝔸ᶠ[F] (algebraMap ℚ F x) := by
  exact DFunLike.congr_fun (Subsingleton.elim
    ((adelicScalar F).comp (algebraMap ℚ 𝔸ᶠ[ℚ]))
    ((algebraMap F 𝔸ᶠ[F]).comp (algebraMap ℚ F))) x

theorem recoverEntries_diagonal (x : J → ℚ) (i : I) :
    recoverEntries L (fun j => algebraMap ℚ 𝔸ᶠ[ℚ] (x j)) i =
      algebraMap F 𝔸ᶠ[F] (L x i) := by
  have e : (∑ j, x j • (Pi.single j 1 : J → ℚ)) = x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← e]
  simp only [recoverEntries,scalar_diagonal,map_sum,map_rat_smul,Finset.sum_apply,
    Pi.smul_apply]
  simp only [Algebra.smul_def,map_mul]

variable [Fintype I] [DecidableEq I]
    {Γ G H : Type} [Group Γ] [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space H]
    (δ : Γ →* G) (σ : Γ →* H)
    {i : G → I → 𝔸ᶠ[F]} {j : H → J → 𝔸ᶠ[ℚ]}

attribute [local instance] Picard.Sim.Away.hausdorff
theorem adelic_of_affine (dense : DenseRange δ)
    (ci : IsClosedEmbedding i) (cj : IsClosedEmbedding j)
    (x : Γ → I → F) (y : Γ → J → ℚ)
    (hx : ∀ g a, i (δ g) a = algebraMap F 𝔸ᶠ[F] (x g a))
    (hy : ∀ g b, j (σ g) b = algebraMap ℚ 𝔸ᶠ[ℚ] (y g b))
    (T : (I → F) →+ (J → ℚ)) (c : J → ℚ)
    (forward : ∀ g, T (x g) + c = y g) (backward : ∀ g, L (y g) = x g) :
    ∃ η : G →* H, IsClosedEmbedding η ∧ (∀ g, η (δ g) = σ g) ∧
      ∀ z b, j (η z) b = extendEntries T (i z) b + algebraMap ℚ 𝔸ᶠ[ℚ] (c b) := by
  let read (z : G) := extendEntries T (i z) + (fun b => algebraMap ℚ 𝔸ᶠ[ℚ] (c b))
  have cr : Continuous read := ((extendEntries_continuous T).comp ci.continuous).add continuous_const
  have f (g : Γ) : read (δ g) = j (σ g) := by
    funext b
    unfold read
    rw [Pi.add_apply,funext (hx g),hy,extendEntries_diagonal,← map_add,← forward]
    rfl
  have back (g : Γ) : recoverEntries L (j (σ g)) = i (δ g) := by
    funext a
    rw [funext (hy g),recoverEntries_diagonal,backward,hx]
  obtain ⟨η,hη,rat⟩ := compare_closures δ σ dense ci cj cr
    ((recoverEntries_continuous L).comp cj.continuous) f back
  refine ⟨η,hη,rat,?_⟩
  have eq : j ∘ η = read := dense.equalizer (cj.continuous.comp hη.continuous) cr
    (funext fun g => by simp only [Function.comp_apply,rat,f])
  exact fun z b => congrFun (congrFun eq z) b

end
end ACSP.Arithmetic.Dihedral
