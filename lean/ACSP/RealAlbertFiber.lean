import ACSP.RealAlbertPaths
import ACSP.AlbertRankIntegral
import ACSP.RealIsometries

/-! # Extension to the real completions and the diagonal at infinity -/
namespace ACSP.Cayley.Double
open Module Topology Hermitian NumberField Arithmetic
open scoped Matrix Matrix.Norms.Elementwise TensorProduct LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group

variable {F V : Type} [Field F] [NumberField F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {τ : F →+* ℝ}

structure RealFiber (M : Composition F V) (τ : F →+* ℝ) where
  O : Type
  [ring : NormedEntries O]
  [normed : NormedSpace ℝ O]
  [conj : StarRing O]
  [scalar : IsScalarTower ℝ O O]
  [comm : SMulCommClass ℝ O O]
  [nt : Nontrivial O]
  [finite : FiniteDimensional ℝ O]
  N : Composition ℝ O
  e : Composition.Extension M N τ
  dim : finrank F V = finrank ℝ O

attribute [instance] RealFiber.ring RealFiber.normed RealFiber.conj RealFiber.scalar
  RealFiber.comm RealFiber.nt RealFiber.finite

namespace RealFiber
variable (T : RealFiber M τ)
open Composition.Tensor
attribute [local instance] Composition.Tensor.entries Composition.Tensor.normed Composition.Tensor.multiplication

def completed (M : Composition F V) (τ : F →+* ℝ) : RealFiber M τ := by
  let _ := τ.toAlgebra
  let _ := conjugation M ℝ (real_dense_albert τ)
  exact {
    O := ℝ ⊗[F] V
    ring := Composition.Tensor.entries F V ℝ
    normed := Composition.Tensor.normed ℝ
    conj := conjugation M ℝ (real_dense_albert τ)
    N := Composition.Tensor.algebra M ℝ (real_dense_albert τ)
    e := extension M ℝ (real_dense_albert τ)
    dim := Module.finrank_baseChange.symm }

def weight (d : Fˣ) (τ : F →+* ℝ) : ℝˣ := Units.map τ.toMonoidHom d

omit [NumberField F] [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
  [FiniteDimensional F V] in
theorem starLaw : ScalarStar ℝ T.O := T.N.scalar

abbrev points (d : Fˣ) := automorphisms (weights (weight d τ)) T.starLaw

def loc (nd : M.Nondegenerate) (d : Fˣ) :
    automorphisms (weights d) M.scalar →* T.points d :=
  T.e.automorphism M.scalar T.starLaw (show τ d.val = (weight d τ).val from rfl) T.dim nd

omit [NumberField F] [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V]
  [FiniteDimensional F V] in
theorem topologies (d : Fˣ) :
    SecondCountableTopology (T.points d) ∧ LocallyCompactSpace (T.points d) ∧
      LocallyPathConnectedSpace (T.points d) := by
  let c := Module.finBasis ℝ (space (weights (weight d τ)) T.starLaw)
  have emb := LocalAlbert.entries_closed c
  exact ⟨emb.toIsEmbedding.secondCountableTopology,emb.locallyCompactSpace,
    LocalAlbert.locally_path_connected _ _⟩

variable (M d)

abbrev full := ∀ τ : F →+* ℝ, (completed M τ).points d

def diagonal (nd : M.Nondegenerate) : automorphisms (weights d) M.scalar →* full M d :=
  MonoidHom.pi fun τ => (completed M τ).loc nd d

end RealFiber
end
end ACSP.Cayley.Double
