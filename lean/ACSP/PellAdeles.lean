import ACSP.PellBounds
import ACSP.AxisDensity

/-! # Recurrence of rational scalar rotations in the finite adeles -/
namespace ACSP.Arithmetic.Pell
open NumberField NumberField.Units
noncomputable section
open Hermitian Hermitian.QuaternionModel Module Topology IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F] {r : F} {u : QuadraticAlgebra F r 0}
    (eq : u.re ^ 2 - r * u.im ^ 2 = 1) (int : IsIntegral ℤ (u.re + u.re))
    (v : HeightOneSpectrum (𝓞 F))
local notation "E" => QuadraticAlgebra F r 0
local notation "K" => v.adicCompletion F
local notation "σ" => algebraMap F (v.adicCompletion F)
variable {D I : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D) {d : I → Fˣ}
    {l j : I} (ne : l ≠ j) (scale : (d l).val = -r * (d j).val)
local notation "τ" => B.toLocal (σ)
local notation "A" => B.completed v
local notation "T" => FiniteIsometries.factors B d
local notation "ρ" => FiniteIsometries.diagonal B d

private theorem scalar_ct {L R : Type} [NontriviallyNormedField L] [NormedRing R]
    [NormedAlgebra L R] : Continuous (algebraMap L R) := continuous_algebraMap _ _

omit [Fintype I] in
include eq int ne in
theorem bounded_entry (x : I → D) (i : I) :
    InCompact (fun n : ℕ => (τ) (rotate l j (u^n) x i)) := by
  have ct : Continuous (algebraMap K A) := scalar_ct
  obtain ⟨cx,cy⟩ := bounded_coordinates eq int v
  by_cases a : i = l
  · subst i
    simp only [left,map_add,map_mul,B.local_scalar]
    exact ((InCompact.constant _).mul (cx.image ct)).add
      ((InCompact.constant _).mul (cy.image ct))
  by_cases b : i = j
  · subst i
    simp only [right ne,map_add,map_mul,B.local_scalar]
    exact ((InCompact.constant _).mul (cx.image ct)).add
      ((InCompact.constant _).mul ((InCompact.constant _).mul (cy.image ct)))
  simp only [away a b]
  exact InCompact.constant _

include int in
theorem bounded_rotation (one : u * star u = 1) :
    InCompact (fun n : ℕ => (ρ (isometry B u one ne scale) v) ^ n) := by
  let g := isometry B u one ne scale
  change InCompact (fun n : ℕ => ((T).loc v g) ^ n)
  simp only [← map_pow]
  apply InCompact.of_closed (LocalIsometry.closed (B.localModel (σ)) (localDiagonal d (σ)))
  apply InCompact.pi
  intro i
  apply InCompact.pi
  intro k
  change InCompact (fun n : ℕ => ((T).model v ((T).loc v (g ^ n))).val (Pi.basisFun A I i) k)
  simp only [IsometryFactors.loc_apply,← basis_map (B.toLocal (σ)) i,
    localGroup,extendGroup_point,Function.comp_apply,g,powers]
  exact bounded_entry (norm one) int v B ne _ k

include int in
theorem moving (one : u * star u = 1) (off : ∀ n : ℕ, 0 < n → (u^n).im ≠ 0)
    (scale : (d l).val = -r * (d j).val) (ne : l ≠ j) :
    LocalAlgebras.Moving (FiniteIsometries.factors B d) l (FiniteIsometries.standard B d) j := by
  intro W hw
  let g := isometry B u one ne scale
  have cp := InCompact.restricted (ρ g) (fun w => bounded_rotation int w B ne scale one)
  obtain ⟨n,pos,hit⟩ := cp.recurrent hw
  refine ⟨g ^ n,?_,?_⟩
  · rw [map_pow]
    exact hit
  unfold g
  rw [powers,left,Pi.basisFun_apply,Pi.single_eq_of_ne ne,Pi.single_eq_same,zero_mul,
    one_mul,zero_add]
  exact (map_ne_zero (algebraMap F D)).mpr (off n pos)

end
end ACSP.Arithmetic.Pell
