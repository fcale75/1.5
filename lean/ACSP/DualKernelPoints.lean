import ACSP.DualTateTest

/-! # The geometric kernel on the odd Tate quotient -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X Y H V : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup V] {B : TatePower F I k J}

namespace DualMaps
variable {q : TateQuotient B X} {D : DualMaps F I k X Y H V}
    {u : ∀ v : OddPlace F, (ringAt v)ˣ} {n : ℕ} {f : H}


theorem integral_of_tests (v : OddPlace F) (a : (ringAt v)ˣ) (x : Vec I (FieldAt v))
    (h : ∀ y : standardGroup v,
      Additive.ofMul (v.adjusted k 0 a (.ofAdd (Sp.form y.val x))) = (0 : Additive kˣ)) :
    x ∈ standardGroup v := by
  have mem : x - 0 ∈ Sp.Parameter.lattice (ringAt v) := by
    apply (v.adjusted_dual k 0 a).separates
    funext l
    have eq : v.adjusted k 0 a (.ofAdd (Sp.form l.val x)) = 1 := h ⟨l.val,l.property⟩
    rw [weight_eq,weight_eq,Sp.skew x,ofAdd_neg,map_inv,eq,inv_one]
    simp [Sp.form]
  rwa [sub_zero] at mem

theorem OnLattices.kernel [Fintype J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (h : D.OnLattices q u n f) (x : X) (hx : D.ev f x = 0) : n • x = 0 := by
  obtain ⟨a,ha⟩ := q.onto x
  obtain ⟨j,odd,kill⟩ := HamiltonCurve.power_odd a
  obtain ⟨s,z,_,e⟩ := q.decompose j odd x (by rw [← ha,← map_nsmul,kill,map_zero])
  rw [e,Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro v hv
  rw [← map_nsmul]
  apply (q.component_zero _ _).mpr
  apply integral_of_tests v (u v) _ (k := k)
  intro y
  have eq := congrArg (D.test v y) hx
  rw [map_zero,e,map_sum,map_sum,Finset.sum_eq_single_of_mem v hv,
    h.at_place] at eq
  · exact eq
  · exact fun w _ ne => h.away w v ne _ _

theorem OnLattices.injective [Fintype J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {e : ℕ} (h : D.OnLattices q u (2^e) f) : Function.Injective (D.ev f) := by
  intro x y eq
  exact sub_eq_zero.mp (q.isogeny.no_two_power e _ (h.kernel (x-y) (by rw [map_sub,eq,sub_self])))

end DualMaps
end
end ACSP.Arithmetic.HamiltonSplit
