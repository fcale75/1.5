import ACSP.SplitNorm
import ACSP.PlaneFrame
import ACSP.LocalConjugacy

/-!
# The special subgroup of a rational frame at a split place

Use the original matrix coordinates throughout. In particular
the fixed frame gives the usual special linear Levi. The image of
a rational isometry in the moving group lies in the corresponding
local subgroup, before any rescaling of the frame.
-/
namespace ACSP.Hermitian.QuaternionModel
open Module SplitUnitary Sp Matrix Filter Topology
open scoped Matrix
noncomputable section
variable {F D P : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}

def frames [TopologicalSpace D] (B : QuaternionModel F D) (d : Fin 3 → Fˣ) :
    Filter (B.PlaneFrame d) :=
  Filter.comap (fun f => (f.w,f.z)) (𝓝 (basis D 1,basis D 2))

namespace Place
variable [Field P] [NeZero (2:P)] (v : Place B P)

abbrev localBasis := Pi.basisFun (B.Local v.σ) (Fin 3)
def vectorAt (x : Fin 3 → D) := B.toLocal v.σ ∘ x

omit [NeZero (2:P)] in
theorem vectorAt_basis (i : Fin 3) : v.vectorAt (basis D i) = v.localBasis i :=
  basis_map (B.toLocal v.σ) i

def subgroup (f : B.PlaneFrame d) : Subgroup (GroupSp (Fin 3) P) :=
  ((B.planeAt d v.σ).special (diagonalEmbedding v.δ)
    (fun i => v.vectorAt (f.vectors i))).comap (v.iso d).toMonoidHom

theorem in_subgroup (f : B.PlaneFrame d) {g : (B.hermitian d).group}
    (h : g ∈ (B.hermitian d).special B.quad.toRingHom f.vectors) :
    v.rational d g ∈ v.subgroup f := by
  change v.iso d ((v.iso d).symm (B.localGroup d v.σ g)) ∈
    (B.planeAt d v.σ).special (diagonalEmbedding v.δ) (fun i => v.vectorAt (f.vectors i))
  rw [MulEquiv.apply_symm_apply]
  exact B.local_special d v.σ v.root v.nr v.nb f.vectors h

theorem subgroup_iff (f : B.PlaneFrame d) (g : GroupSp (Fin 3) P) :
    g ∈ v.subgroup f ↔ v.iso d g ∈ (B.planeAt d v.σ).special (diagonalEmbedding v.δ)
      ![v.localBasis 0,v.vectorAt f.w,v.vectorAt f.z] := by
  have eq : (fun i => v.vectorAt (f.vectors i)) =
      ![v.localBasis 0,v.vectorAt f.w,v.vectorAt f.z] := by
    funext i
    fin_cases i
    · exact v.vectorAt_basis 0
    · rfl
    · rfl
  unfold subgroup
  rw [eq]
  rfl

theorem standard_iff (d : Fin 3 → Fˣ) (g : GroupSp (Fin 3) P) :
    g ∈ (specialLevi (Fin 3) P).range ↔ v.iso d g ∈
      (B.planeAt d v.σ).special (diagonalEmbedding v.δ)
        ![v.localBasis 0,v.localBasis 1,v.localBasis 2] := by
  have eq : ![v.localBasis 0,v.localBasis 1,v.localBasis 2] = (v.localBasis : Fin 3 → _) := by
    funext i; fin_cases i <;> rfl
  rw [eq]
  change _ ↔ v.iso d g ∈ B.localSpecial d v.σ v.root v.nr v.nb
  rw [← atSplit_special]
  exact ⟨fun ⟨x,h⟩ => ⟨x,congrArg (v.iso d) h⟩,
    fun ⟨x,h⟩ => ⟨x,(v.iso d).injective h⟩⟩

omit [NeZero (2:P)] in
theorem local_orthogonal {x y : Fin 3 → D} (h : (B.hermitian d).h x y = 0) :
    (B.planeAt d v.σ).h (v.vectorAt x) (v.vectorAt y) = 0 := by
  rw [vectorAt,vectorAt,planeAt,local_form,h,map_zero]

omit [NeZero (2:P)] in
theorem local_unit {i : Fin 3} (h : d i = 1) :
    (B.planeAt d v.σ).h (v.localBasis i) (v.localBasis i) = 1 := by
  rw [← vectorAt_basis,vectorAt,planeAt,local_form,normalized B d h,map_one]

end Place
end
end ACSP.Hermitian.QuaternionModel
