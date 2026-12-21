import ACSP.LeftNormDifference

/-! # Frobenius traces of opposite sign and a single common denominator -/
namespace ACSP.Hecke.GaloisFamily
open OddDivision
noncomputable section
variable {K k Q I : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Field k] [CharP k 2] (P : GaloisFamily K I Q) (σ : order K →+* k)
local notation "R" => order K

/-- Apply the finite quotient argument to the diagonal action on the traces
themselves. This needs no family of Galois representations for the norm forms. -/
theorem opposite [Finite I] {d : R} (nd : d ≠ 0) (q : Q) :
    ∃ q', P.sign q' = !(P.sign q) ∧
      ∀ i, ∃ e : R, σ e = 0 ∧ P.eig i q' - P.eig i q = d * e := by
  let red : (I → R) →ₛₗ[σ] (I → k) := ClassSet.coefficients σ
  let t (q : Q) : (I → k) →ₗ[k] I → k :=
    LinearMap.pi fun i => σ (P.eig i q) • LinearMap.proj i
  let D : Systems σ (algebraMap (R) K) red t I P.wild := {
    T := fun a => LinearMap.pi fun i => P.eig i a • LinearMap.proj i
    reduce := fun a z => funext fun i => by
      simp only [red,t,ClassSet.coefficients,LinearMap.pi_apply,LinearMap.smul_apply,
        LinearMap.proj_apply,smul_eq_mul,LinearMap.coe_mk,AddHom.coe_mk,map_mul]
    coord := fun i => (LinearMap.proj i).comp (ClassSet.coefficients (algebraMap (R) K))
    eig := P.eig
    eigen := fun i a z => by
      simp only [LinearMap.comp_apply,ClassSet.coefficients,LinearMap.pi_apply,LinearMap.smul_apply,
        LinearMap.proj_apply,smul_eq_mul,LinearMap.coe_mk,AddHom.coe_mk,map_mul]
    sep := by
      have _ := fraction K
      intro z h
      exact funext fun i => (IsFractionRing.injective (R) K) ((h i).trans (map_zero _).symm)
    inertia := P.inertia
    odd := P.order_odd
    frobenius := P.hit σ }
  obtain ⟨F,N,_,_,_,_,⟨data⟩⟩ := P.all_precisions D rfl d nd
  exact match_prime D data q

/-- After choosing an integral vector, clear denominators in the finitely many
summands of its characteristic-zero expansion. -/
theorem integral_difference [Fintype I] {C : Type} [Finite C] (f : I → C → K) (q : Q) :
    ∃ q', P.sign q' = !(P.sign q) ∧ ∃ w : C → R, (∀ c, σ (w c) = 0) ∧
      ∀ c, (w c).val = ∑ i,
        ((P.eig i q').val - (P.eig i q).val) * f i c := by
  classical
  have _ := fraction K
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (R)) (fun x : I × C => f x.1 x.2)
  have den (i : I) (c : C) : ∃ a : R, a.val = d.val.val * f i c := by
    obtain ⟨a,ha⟩ := hd (i,c)
    exact ⟨a, by simpa only [Algebra.smul_def] using! ha⟩
  choose a ha using den
  obtain ⟨q',hs,hq⟩ := P.opposite σ (nonZeroDivisors.ne_zero d.property) q
  choose b hb he using hq
  let J := (Finset.univ : Finset I)
  refine ⟨q',hs,fun c => ∑ i ∈ J, b i * a i c,fun c => ?_,fun c => ?_⟩
  · simp only [map_sum,map_mul,hb,zero_mul,Finset.sum_const_zero]
  rw [show (∑ i ∈ J, b i * a i c).val = ∑ i, (b i * a i c).val from
    map_sum (order K).subtype (fun i => b i * a i c) J]
  apply Finset.sum_congr rfl
  intro i _
  have eq : (P.eig i q').val - (P.eig i q).val = d.val.val * (b i).val :=
    congrArg Subtype.val (he i)
  rw [Subring.coe_mul,ha,eq]
  ring

end
end ACSP.Hecke.GaloisFamily
