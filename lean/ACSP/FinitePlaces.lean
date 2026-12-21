import ACSP.SmallScalars
import ACSP.MatrixTopology

/-!
# The rational group at a finite set of places

The topologies used for the two changes of basis come from the
selected completions. Scalar weak approximation and the coordinate
description give approximation on each represented norm quadric.
-/
namespace ACSP.Hermitian
open Topology Filter
noncomputable section

variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}

structure FinitePlaces (B : QuaternionModel F D) where
  S : Type
  [fin : Finite S]
  [ne : Nonempty S]
  P : S → Type
  A : S → Type
  [field : ∀ s, NontriviallyNormedField (P s)]
  [char : ∀ s, CharZero (P s)]
  [alg : ∀ s, Algebra F (P s)]
  [complete : ∀ s, CompleteSpace (P s)]
  [ring : ∀ s, NormedRing (A s)]
  [nontrivA : ∀ s, Nontrivial (A s)]
  [charA : ∀ s, CharZero (A s)]
  [algA : ∀ s, NormedAlgebra (P s) (A s)]
  [starA : ∀ s, StarRing (A s)]
  [contA : ∀ s, ContinuousStar (A s)]
  [completeA : ∀ s, CompleteSpace (A s)]
  v : S → AbsoluteValue F ℝ
  nt : ∀ s, (v s).IsNontrivial
  sep : Pairwise fun i j => ¬(v i).IsEquiv (v j)
  norm : ∀ s x, ‖algebraMap F (P s) x‖ = v s x
  dense : ∀ s, DenseRange (algebraMap F (P s))
  localModel : ∀ s, QuaternionModel (P s) (A s)
  f : D →+* ∀ s, A s
  st : ∀ x, f (star x) = star (f x)
  coord : ∀ x s, f (B.vector x) s =
    (localModel s).vector (fun j => algebraMap F (P s) (x j))

attribute [instance] FinitePlaces.fin FinitePlaces.ne FinitePlaces.field FinitePlaces.char
  FinitePlaces.alg FinitePlaces.complete FinitePlaces.ring FinitePlaces.charA FinitePlaces.nontrivA
  FinitePlaces.algA FinitePlaces.starA FinitePlaces.contA FinitePlaces.completeA

namespace FinitePlaces
variable (V : FinitePlaces B)

@[instance_reducible] def topology : TopologicalSpace D := TopologicalSpace.induced V.f inferInstance

theorem inducing : letI := V.topology; IsInducing V.f := IsInducing.induced _

theorem embedding : letI := V.topology; IsEmbedding V.f :=
  letI := V.topology
  haveI : Nontrivial (∀ s, V.A s) :=
    ⟨0,1,fun e => V.ne.elim fun s => zero_ne_one (congrFun e s)⟩
  ⟨V.inducing,V.f.injective⟩

theorem denseRange : DenseRange V.f :=
  dense_quaternions V.nt V.sep V.norm V.dense B V.localModel V.coord

theorem nondiscrete : letI := V.topology; NeBot (𝓝[≠] (0:D)) :=
  letI := V.topology
  topology_nondiscrete V.P V.inducing V.denseRange

theorem approximation [CharZero F] : letI := V.topology; NormApproximation D :=
  letI := V.topology
  quaternion_approximation V.nt V.sep V.norm V.dense B V.localModel V.coord V.inducing V.st

end FinitePlaces

variable {G : Type} [Group G] [TopologicalSpace G] {d : Fin 3 → Fˣ}

structure Projection (B : QuaternionModel F D) (d : Fin 3 → Fˣ)
    (ρ : (B.hermitian d).group →* G) where
  places : FinitePlaces B
  L : Type
  [group : Group L]
  [top : TopologicalSpace L]
  π : G →* L
  op : IsOpenMap π
  ct : Continuous π
  U : L → ∀ s, (Fin 3 → places.A s) → Fin 3 → places.A s
  ind : IsInducing U
  ext : ∀ g s, U (π (ρ g)) s = extendLinear (atPlace places.f s) g.val.toLinearMap

attribute [instance] Projection.group Projection.top

namespace Projection
variable {ρ : (B.hermitian d).group →* G} (q : Projection B d ρ)

theorem matrix : letI := q.places.topology
    TopologicalSpace.induced (B.hermitian d).matrix inferInstance =
      TopologicalSpace.induced (q.π.comp ρ) inferInstance :=
  letI := q.places.topology
  matrix_topology (q.π.comp ρ) q.U q.places.inducing q.ind q.ext

end Projection
end
end ACSP.Hermitian
