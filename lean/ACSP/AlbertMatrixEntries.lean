import ACSP.AlbertMatrixTopology

/-! # An automorphism and its inverse as a closed set of coordinates -/
namespace ACSP.Cayley.Double
open Matrix Module Topology
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
variable {K O I : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O] [IsScalarTower K O O]
    [SMulCommClass K O O] [FiniteDimensional K O] {d : Kˣ} {S : ScalarStar K O}
    [Fintype I] [DecidableEq I] (b : Basis I K (space (weights d) S))
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S

namespace LocalAlbert
attribute [local instance] LocalAlbert.group
local notation "Idx" => Bool × I × I


def entries (g : G) (p : Idx) : K :=
  mat b (if p.1 then g⁻¹ else g) p.2.1 p.2.2

def matrixAt (t : Bool) (x : Idx → K) : Matrix I I K :=
  Matrix.of fun i j => x (t,i,j)

omit [CharZero K] [CompleteSpace K] [FiniteDimensional K O] in
theorem matrix_entries (g : G) (t : Bool) :
    matrixAt t (entries b g) = mat b (if t then g⁻¹ else g) := rfl

omit [CompleteSpace K] [CharZero K] [Fintype I] [DecidableEq I] in
theorem matrixAt_continuous (t : Bool) :
    Continuous (matrixAt (I := I) (K := K) t) :=
  continuous_matrix fun i j => continuous_apply (t,i,j)

omit [CharZero K] in
theorem entries_embedding : IsEmbedding (entries b) := by
  have ct : Continuous (entries b) := by
    apply continuous_pi
    rintro ⟨t,i,j⟩
    cases t
    · exact (continuous_apply_apply i j).comp (embedding b).continuous
    · exact (continuous_apply_apply i j).comp ((embedding b).continuous.comp continuous_inv)
  exact ⟨IsInducing.of_comp ct (matrixAt_continuous false) (embedding b).toIsInducing,
    fun _ _ e => injective b (congrArg (matrixAt false) e)⟩

omit [CompleteSpace K] [CharZero K] [FiniteDimensional K O] [IsScalarTower K O O] [SMulCommClass K O O] in
theorem from_mul {A B : Matrix I I K} (h : A * B = 1) :
    (fromMatrix b A).comp (fromMatrix b B) = LinearMap.id := by
  apply (LinearMap.toMatrix b b).injective
  rw [LinearMap.toMatrix_comp b b b,LinearMap.toMatrix_id]
  simpa only [fromMatrix,LinearEquiv.apply_symm_apply] using h

omit [CompleteSpace K] [CharZero K] [FiniteDimensional K O] in
theorem range_entries (x : Idx → K) :
    x ∈ Set.range (entries b) ↔
      matrixAt false x * matrixAt true x = 1 ∧
      matrixAt true x * matrixAt false x = 1 ∧
      ∀ y : J, fromMatrix b (matrixAt false x) (sq y) =
        sq (fromMatrix b (matrixAt false x) y) := by
  constructor
  · rintro ⟨g,rfl⟩
    simp only [matrix_entries,Bool.false_eq_true,ite_false,ite_true,← map_mul,
      inv_mul_cancel,mul_inv_cancel,map_one,read_mat,LinearEquiv.coe_coe,true_and]
    exact g.property
  rintro ⟨lr,rl,h⟩
  let f : J ≃ₗ[K] J := LinearEquiv.ofLinearMap _ _ (from_mul b lr) (from_mul b rl)
  let g : G := ⟨f,h⟩
  have first : mat b g = matrixAt false x :=
    (LinearMap.toMatrix b b).apply_symm_apply _
  have last : mat b g⁻¹ = matrixAt true x :=
    (LinearMap.toMatrix b b).apply_symm_apply _
  refine ⟨g,?_⟩
  funext ⟨t,i,j⟩
  cases t
  · exact congrArg (fun m : Matrix I I K => m i j) first
  exact congrArg (fun m : Matrix I I K => m i j) last

theorem sq_ct : Continuous (fun y : J => sq y) := by
  have h : Continuous (fun y : J => (jordanProduct d S).mul y y) :=
    (jordanProduct d S).mul.continuous.clm_apply continuous_id
  simpa only [jordanProduct_apply,jordan_self] using h

theorem entries_closed : IsClosedEmbedding (entries b) := by
  refine ⟨entries_embedding b,?_⟩
  change IsClosed {x | x ∈ Set.range (entries b)}
  simp only [range_entries,Set.ofPred_and,Set.ofPred_forall]
  have l := matrixAt_continuous (I := I) (K := K) false
  have r := matrixAt_continuous (I := I) (K := K) true
  exact (isClosed_eq (l.mul r) continuous_const).inter
    ((isClosed_eq (r.mul l) continuous_const).inter
      (isClosed_iInter fun y => isClosed_eq ((read b (sq y)).comp l)
        (sq_ct.comp ((read b y).comp l))))

end LocalAlbert
end
end ACSP.Cayley.Double
