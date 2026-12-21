import ACSP.PlaneCoordinates
import ACSP.FiniteProjection

/-!
# Local matrix realizations at a finite set of primes

We use one finite set containing the places of the approximation argument.
A change of local coordinates does not affect any of the projection kernels.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t m n ℓ : ℕ} [Fact t.Prime] [Fact m.Prime] [Fact n.Prime] [Fact ℓ.Prime]
    {L M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace AmbientPlane
variable {Y : AmbientPlane B d M}

structure Matrices (Y : AmbientPlane B d M) where
  V : FinitePlaces B
  index : V.S → Pl
  inj : Function.Injective index
  act : ∀ s, M.G (index s) → (Fin 3 → V.A s) → Fin 3 → V.A s
  ind : ∀ s, IsInducing (act s)
  ext : ∀ s g, act s (Y.loc (index s) g) = extendLinear (atPlace V.f s) g.val.toLinearMap

namespace Matrices
variable (Z : Y.Matrices)

def projection : Projection B d Y.diagonal where
  places := Z.V
  L := ∀ s, M.G (Z.index s)
  π := M.project Z.index
  op := M.project_open Z.index Z.inj
  ct := M.project_continuous Z.index
  U g s := Z.act s (g s)
  ind := IsInducing.piMap Z.ind
  ext g s := Z.ext s g

theorem kernel {w : Pl} (hw : w ∈ Set.range Z.index) :
    Z.projection.π.ker ≤ (M.factor w).proj.ker :=
  M.project_ker Z.index hw

theorem split_kernel {x : Place B ℚ_[t]} (c : Y.Chart x)
    (h : EmbeddingPrime.place x.σ ∈ Set.range Z.index) :
    Z.projection.π.ker ≤ c.place.factor.proj.ker := by
  intro g hg
  change c.e.symm ((M.factor (EmbeddingPrime.place x.σ)).proj g) = 1
  rw [MonoidHom.mem_ker.mp (Z.kernel h hg),map_one]

theorem part_kernel {x : Place B ℚ_[t]} (c : Y.Chart x)
    (h : EmbeddingPrime.place x.σ ∈ Set.range Z.index) :
    Z.projection.π.ker ≤ c.place.factor.part.ker := by
  intro g hg
  change c.place.factor.incl (c.place.factor.proj g) = 1
  rw [MonoidHom.mem_ker.mp (Z.split_kernel c h hg),map_one]

theorem div_kernel {P : LocalGroups.LocalNorms (F := F) L} (C : PlaneCoordinates r Y P)
    (h : C.w ∈ Set.range Z.index) : Z.projection.π.ker ≤ C.division.proj.ker := by
  intro g hg
  change C.group.symm ((M.factor C.w).proj g) = 1
  rw [MonoidHom.mem_ker.mp (Z.kernel h hg),map_one]

structure AtSplit (Z : Y.Matrices) (x : Place B ℚ_[t]) where
  s : Z.V.S
  eq : Z.index s = EmbeddingPrime.place x.σ
  f : Z.V.A s → Matrix (Fin 2) (Fin 2) ℚ_[t]
  ct : Continuous f
  compat : ∀ a, f (Z.V.f a s) = x.δ (B.toLocal x.σ a)

theorem AtSplit.continuous {x : Place B ℚ_[t]} {Z : Y.Matrices} (c : Z.AtSplit x) :
    letI := Z.V.topology
    x.continuousAtPlace := by
  let _ := Z.V.topology
  have eq : x.δ ∘ B.toLocal x.σ = fun a => c.f (Z.V.f a c.s) :=
    funext fun a => (c.compat a).symm
  unfold Place.continuousAtPlace
  rw [eq]
  exact c.ct.comp ((continuous_apply c.s).comp Z.V.inducing.continuous)

end Matrices
end AmbientPlane
end
end ACSP.Arithmetic
