import ACSP.PairBounds

/-! # Transporting a bounded family from the moving basis to the adelic group -/
namespace ACSP.Arithmetic.Pair
open NumberField Hermitian Hermitian.QuaternionModel Module Topology IsDedekindDomain Filter
open Matrix Hermitian.Form SplitSL SingleFactor
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "E" => QuadraticAlgebra F B.a 0
local notation "K" => v.adicCompletion F
local notation "A" => B.completed v
local notation "σ" => algebraMap F (v.adicCompletion F)
local notation "τ" => B.toLocal (σ)
local notation "φ" => RingHom.comp (τ) B.quad.toRingHom
local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition
variable {d : Fin 3 → Fˣ} (z : B.PlaneFrame d) (M : SpecialLinearGroup (Fin 3) (QuadraticAlgebra F B.a 0))
local notation "Z" => z.basis (B.first_norm d) (by simp)
local notation "T" => FiniteIsometries.factors B d
local notation "ρ" => FiniteIsometries.diagonal B d
local notation "H" => B.hermitian d
local notation "ι" => B.quad.toRingHom

set_option maxHeartbeats 700000 in
theorem bounded_column (bound : Bounded B v M) (j k : Fin 3) :
    InCompact (fun n : ℕ => (τ) (columnAction ι Z (M^n) (Z j) k)) := by
  simp only [columnAction_apply,combine,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul]
  have a (l : Fin 3) : InCompact (fun n : ℕ => (τ) (ι ((M^n).val l j))) := bound l j
  exact (((a 0).mul (InCompact.constant _)).add
    ((a 1).mul (InCompact.constant _))).add ((a 2).mul (InCompact.constant _))

theorem bounded_action (bound : Bounded B v M) (x : Fin 3 → D) (k : Fin 3) :
    InCompact (fun n : ℕ => (τ) (columnAction ι Z (M^n) x k)) := by
  rw [← (Z).sum_repr x]
  simp only [map_smul,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul]
  have h (j : Fin 3) := bounded_column B v z M bound j k
  exact (((InCompact.constant _).mul (h 0)).add
    ((InCompact.constant _).mul (h 1))).add ((InCompact.constant _).mul (h 2))

theorem bounded_adelic (bound : Bounded B v M) (g : (H).group)
    (hg : g.val = columnAction ι Z M) :
    InCompact (fun n : ℕ => (ρ g v)^n) := by
  change InCompact (fun n : ℕ => ((T).loc v g) ^ n)
  simp only [← map_pow]
  apply InCompact.of_closed (LocalIsometry.closed (B.localModel (σ)) (localDiagonal d (σ)))
  apply InCompact.pi
  intro i
  apply InCompact.pi
  intro k
  change InCompact (fun n : ℕ => ((T).model v ((T).loc v (g ^ n))).val (Pi.basisFun A (Fin 3) i) k)
  have power (n : ℕ) : (g^n).val = columnAction ι Z (M^n) := by
    rw [map_pow,← hg]
    rfl
  simp only [IsometryFactors.loc_apply,← basis_map (B.toLocal (σ)) i,
    localGroup,extendGroup_point,Function.comp_apply,power]
  exact bounded_action B v z M bound _ k

variable (b : Fin 3 → Fˣ)
    (gram : ∀ k l, (B.hermitian d).h (z.vectors k) (z.vectors l) =
      algebraMap F D ((gramMatrix b).val k l))
    {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p])
local notation "L" => FiniteIsometries.groups B d
local notation "G" => RingHom.mapMatrix (algebraMap F E) (Matrix.diagonal fun k : Fin 3 => (b k : F))

def coordinates : SpecialLinearGroup (Fin 3) ℚ_[p] →* (L).G x.prime :=
  ((T).chart x).toMonoidHom.comp (x.frameInclusion z)

theorem inducing : IsInducing (coordinates B z x) :=
  ((T).chart x).toHomeomorph.isInducing.comp (x.frame_embedding z).isInducing

include gram in
theorem lift (eq : M.valᵀ * G * (starRingEnd E).mapMatrix M.val = G) :
    ∃ g ∈ (specialGroup z).map ρ,
      ((L).factor x.prime).proj g =
        coordinates B z x (SpecialLinearGroup.map x.firstEmbedding M) ∧
      ∀ w, Bounded B w M → InCompact (fun n : ℕ => g w ^ n) := by
  have h : (H).Preserves (columnAction ι Z M) := by
    apply ((H).unitary_iff Z ι (starRingEnd E) G
      (fun y => (B.quad_conj y).symm) _ B.quad_injective M).mpr
    · exact eq
    · intro k l
      have u := gram k l
      rw [Picard.Sim.basis_vectors] at u
      exact u.trans (B.quad.commutes _).symm
  let g : (H).group := ⟨columnAction ι Z M,h⟩
  have cols (j : Fin 3) : g.val (z.vectors j) = combine ι z.vectors M.val j := by
    rw [Picard.Sim.basis_vectors z]
    exact columnAction_apply _ _ _ _
  refine ⟨ρ g,⟨g,⟨M,cols⟩,rfl⟩,?_,fun w bound => bounded_adelic B w z M bound g rfl⟩
  change (T).loc x.prime g = (T).chart x (x.frameInclusion z _)
  rw [x.frame_projection z M cols,(T).chart_rational]

end
end ACSP.Arithmetic.Pair
