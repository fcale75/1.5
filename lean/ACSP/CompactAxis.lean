import ACSP.CoordinateAction

/-!
# Compact representatives on a single coordinate

The adelic isometry group itself may have noncompact quotient. The
single-coordinate norm-one group has compact quotient, and its rational
points map to rational isometries. This gives compact representatives
for the conjugators that we need at a split place.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
variable {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}

namespace LocalAlgebras
variable (J : LocalAlgebras B P) (Q : IsometryFactors B d M) (l : I)

open ClassSet
variable (std : Q.standard) (v : HeightOneSpectrum (𝓞 F))

theorem coordinate_single (x : (P.norms.n v).ker) :
    (J.coordinateAxis Q l std).action ((P.norms.part v).incl x) =
      (M.factor v).incl (J.coordinateAction Q l v x) := by
  apply RestrictedProduct.ext
  intro w
  change J.coordinateAction Q l w (P.norms.coordinate w ((P.norms.part v).incl x)) =
    (M.factor w).proj ((M.factor v).incl (J.coordinateAction Q l v x))
  by_cases h : w = v
  · subst w
    rw [(M.factor v).left]
    exact congrArg (J.coordinateAction Q l v) ((P.norms.part v).left x)
  rw [M.disjoint h,P.norms.part_disjoint w h,map_one]

theorem coordinate_rational (u : unitary D) :
    (J.coordinateAxis Q l std).action (J.points.normOne u) =
      Q.diagonal std (B.axis d l u) := by
  apply RestrictedProduct.ext
  exact fun w => (J.coordinateAction_rational Q l w u).symm

theorem compact_axis :
    (M.factor v).CompactModulo (adelic (Q.diagonal std) ⊤) (J.coordinateAction Q l v).range := by
  let _ := FiniteIdeles.separated F
  have cc := CompactClasses.of_kernel (e := P.norms.ν.ker.subtype) IsEmbedding.subtypeVal
    (Subgroup.range_subtype _) P.norms.continuous _ J.compact_normOne
  let X := J.coordinateAxis Q l std
  obtain ⟨C,c,cover⟩ := cc
  refine ⟨X.action '' C,c.image X.continuous,?_⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨_,⟨u,rfl⟩,k,hk,e⟩ := cover ((P.norms.part v).incl x)
  refine ⟨Q.diagonal std (B.axis d l u),
    (Subgroup.map _ ⊤).le_topologicalClosure ⟨_,trivial,rfl⟩,_,⟨k,hk,rfl⟩,?_⟩
  rw [← J.coordinate_single Q l std v,e,map_mul,J.coordinate_rational]

end LocalAlgebras
end
end ACSP.Arithmetic
