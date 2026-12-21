import ACSP.HamiltonCechData
import ACSP.ThetaPowerTransfer
import ACSP.DualThetaPairing

/-! # Dividing the torsion points on the quotient -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical
open Sp Sp.Parameter IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper

variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
include q in
theorem TateQuotient.divide_odd (j m : OddIndex) (x : X₀) (hx : j.n^2 • x = 0) :
    ∃ z : X₀, m.n • z = x := by
  obtain ⟨s,y,_,hy⟩ := q.decompose _ (j.odd.pow) _ hx
  refine ⟨∑ v ∈ s, q.component v (m.rep (y v)),?_⟩
  rw [Finset.smul_sum,hy]
  exact Finset.sum_congr rfl (fun v _ => by rw [← map_nsmul,m.recover])

include q in
theorem TateQuotient.upper_points (j : OddIndex) (x y : PointGroup X₀ j) :
    ∃ u v : PointGroup X₀ (j*j),
      (j*j).n • u.toAdd.val = x.toAdd.val ∧ j.n • v.toAdd.val = y.toAdd.val := by
  obtain ⟨z,hz⟩ := q.divide_odd j (j*j) _ x.toAdd.property
  obtain ⟨t,ht⟩ := q.divide_odd j j _ y.toAdd.property
  have zx : (j*j).n^2 • z = 0 := by
    rw [sq,mul_smul,hz,OddIndex.n_mul,← sq]
    exact x.toAdd.property
  have ty : (j*j).n^2 • t = 0 := by
    rw [OddIndex.n_mul,show (j.n*j.n)^2 = j.n * (j.n^2*j.n) by ring,
      mul_smul,mul_smul,ht,y.toAdd.property,smul_zero]
  exact ⟨.ofAdd ⟨z,zx⟩,.ofAdd ⟨t,ty⟩,hz,ht⟩

end
end ACSP.Arithmetic.HamiltonSplit
