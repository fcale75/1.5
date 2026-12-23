import ACSP.DihedralOrderAlmost

/-! # Conjugation and the scalar one half in the completed order -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => B.completed v
namespace Coordinates

variable (S : StarSubalgebra ℤ D) (ord : IsOrder S.toSubalgebra)
local notation "Rᵥ" => completedOrder B v S

theorem order_star {x : Dᵥ} (hx : x ∈ Rᵥ) : star x ∈ Rᵥ := by
  have sub : closure (localMap B v '' (S : Set D)) ⊆ star ⁻¹' (Rᵥ : Set (Dᵥ)) := by
    apply closure_minimal _ ((closed B v S).preimage continuous_star)
    rintro _ ⟨z,hz,rfl⟩
    change star (localMap B v z) ∈ Rᵥ
    have e : localMap B v (star z) = star (localMap B v z) := B.local_star (scalarMap v) _
    rw [← e]
    exact local_mem B v S (S.star_mem' hz)
  exact sub hx

include ord in
theorem scalar_mem (q : ℚ) (hq : scalarMap v q ∈ Oᵥ) :
    localMap B v (algebraMap ℚ D q) ∈ Rᵥ := by
  have := order_lattice S.toSubalgebra ord
  obtain ⟨b⟩ := order_basis B S.toSubalgebra ord
  have h : (1 : D) ∈ S.toSubalgebra.toSubmodule := S.one_mem
  let e := (Basis.extendOfIsLattice ℚ (M := S.toSubalgebra.toSubmodule) b).equivFun
  change localMap B v (algebraMap ℚ D q) ∈ closure (localMap B v '' (S.toSubalgebra.toSubmodule : Set D))
  rw [order_closure B v (L := S.toSubalgebra.toSubmodule) b,Set.mem_preimage,rational]
  intro i
  change scalarMap v (e (algebraMap ℚ D q) i) ∈ Oᵥ
  have one : scalarMap v (e 1 i) ∈ Oᵥ := (integer_test _).mp
    ((member (L := S.toSubalgebra.toSubmodule) b 1).mp h i) v
  rw [show algebraMap ℚ D q = q • (1:D) by rw [Algebra.smul_def,mul_one],
    map_smul,Pi.smul_apply,smul_eq_mul,map_mul]
  exact mul_mem hq one

def halfScalar : Dᵥ := localMap B v (algebraMap ℚ D (2:ℚ)⁻¹)

theorem half_twice : halfScalar B v + halfScalar B v = 1 := by
  rw [halfScalar,← map_add,← map_add,show (2:ℚ)⁻¹ + 2⁻¹ = 1 by norm_num,map_one,map_one]

include ord in
theorem half_mem (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal) : halfScalar B v ∈ Rᵥ := by
  apply scalar_mem B v S ord
  rw [map_inv₀,map_ofNat]
  exact HamiltonSplit.half v odd

include ord in
theorem half_auxiliary (hp : 2 < p) :
    let w := Auxiliary.EmbeddingPrime.place (algebraMap ℚ ℚ_[p])
    halfScalar B w ∈ completedOrder B w S := by
  intro w
  apply half_mem B w S ord
  intro h
  have d : p ∣ 2 := (Auxiliary.EmbeddingPrime.nat_mem (algebraMap ℚ ℚ_[p]) 2).mp (by
    rw [Nat.cast_ofNat]
    exact h)
  exact hp.not_ge (Nat.le_of_dvd (by decide) d)

end Coordinates
end
end ACSP.Hermitian.Orders
