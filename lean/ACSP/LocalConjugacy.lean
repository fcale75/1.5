import ACSP.ScalarBasis
import ACSP.LocalAxes

/-!
# Local conjugacy for the unitary subgroups

K can be a quadratic field or the split quadratic algebra. A diagonal
change by nonzero ground field scalars preserves the subgroup. Thus
the small isometry on the normalized axes conjugates the original
subgroup to the one defined by the unnormalized axes.
-/
namespace ACSP.Hermitian.Form
open Matrix Filter Topology
open scoped Matrix

section
variable {K D V : Type*} [CommRing K] [Ring D] [StarRing D]
    [AddCommGroup V] [Module D V] (ι : K →+* D) (v : Fin 3 → V) {H : Form D V}

theorem conjugate_special (T g : H.group) :
    T * g * T⁻¹ ∈ H.special ι (fun j => T.val (v j)) ↔ g ∈ H.special ι v := by
  have eq (j : Fin 3) : (T * g * T⁻¹).val (T.val (v j)) = T.val (g.val (v j)) := by
    change T.val (g.val (T.val.symm (T.val (v j)))) = _
    rw [LinearEquiv.symm_apply_apply]
  have lin (M : Matrix (Fin 3) (Fin 3) K) (j : Fin 3) :
      combine ι (fun i => T.val (v i)) M j = T.val (combine ι v M j) := by
    simp only [combine,map_sum,map_smul]
  constructor
  · rintro ⟨M,hm⟩
    exact ⟨M,fun j => T.val.injective ((eq j).symm.trans ((hm j).trans (lin _ j)))⟩
  rintro ⟨M,hm⟩
  exact ⟨M,fun j => (eq j).trans ((congrArg T.val (hm j)).trans (lin _ j).symm)⟩

theorem changed_basis {L N : Matrix (Fin 3) (Fin 3) K} (inv : L*N = 1) (back : N*L = 1)
    (g : H.group) : g ∈ H.special ι (combine ι v L) ↔ g ∈ H.special ι v := by
  refine ⟨return_basis ι v inv,?_⟩
  intro hg
  apply return_basis ι _ back
  have e : combine ι (combine ι v L) N = v := by
    funext j
    rw [combine_mul,inv,combine_one]
  rwa [e]

variable {P : Type*} [Field P] [Algebra P D] [Algebra P K]

theorem diagonal_basis (base : ∀ a : P, ι (algebraMap P K a) = algebraMap P D a)
    {a b : P} (na : a ≠ 0) (nb : b ≠ 0) (e x y : V) (g : H.group) :
    g ∈ H.special ι ![e,algebraMap P D a • x,algebraMap P D b • y] ↔
      g ∈ H.special ι ![e,x,y] := by
  let j := algebraMap P K
  let L := diagonal ![(1:K),j a,j b]
  let N := diagonal ![(1:K),j a⁻¹,j b⁻¹]
  have inv : L*N = 1 := by
    unfold L N
    rw [diagonal_mul_diagonal]
    have eq : (fun i : Fin 3 => ![1,j a,j b] i * ![1,j a⁻¹,j b⁻¹] i) = fun _ => 1 := by
      funext i
      fin_cases i <;> simp [← map_mul,na,nb]
    rw [eq,diagonal_one]
  have back : N*L = 1 := by
    rw [← inv]
    unfold L N
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_comm]
  have eq : combine ι ![e,x,y] L =
      ![e,algebraMap P D a • x,algebraMap P D b • y] := by
    funext i
    fin_cases i <;> simp [combine,Fin.sum_univ_three,L,j,diagonal_apply,base]
  rw [← eq,changed_basis ι _ inv back]

end

variable {K D V P : Type*} [NormedRing D] [CompleteSpace D] [StarRing D] [ContinuousStar D]
    [AddCommGroup V] [Module D V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul D V] {H : Form D V} {e u z : V}
    [NontriviallyNormedField P] [CharZero P] [NormedAlgebra P D] [CommRing K] [Algebra P K]

theorem local_conjugacy (ct : Continuous (fun p : V × V => H.h p.1 p.2))
    (B : QuaternionModel P D) (ι : K →+* D)
    (base : ∀ a : P, ι (algebraMap P K a) = algebraMap P D a)
    (uu : H.h u u = 1) (zz : H.h z z = 1)
    (eu : H.h e u = 0) (ez : H.h e z = 0) (uz : H.h u z = 0)
    {U : Set (V → V)} (near : U ∈ 𝓝 id) :
    ∀ᶠ p : V × V in 𝓝 (u,z), H.h e p.1 = 0 → H.h e p.2 = 0 → H.h p.1 p.2 = 0 →
      ∃ T : H.group, (T.val : V → V) ∈ U ∧ T.val e = e ∧
        ∀ g : H.group, T*g*T⁻¹ ∈ H.special ι ![e,p.1,p.2] ↔ g ∈ H.special ι ![e,u,z] := by
  filter_upwards [local_pair ct B uu zz eu ez uz near] with p choose ex ey xy
  obtain ⟨a,b,t,na,nb,small,pres,fix,first,second⟩ := choose ex ey xy
  let T : H.group := ⟨t,pres⟩
  refine ⟨T,small,fix,?_⟩
  intro g
  have eq : (fun i => T.val (![e,u,z] i)) =
      ![e,algebraMap P D a • p.1,algebraMap P D b • p.2] := by
    funext i
    fin_cases i <;> simp [T,fix,first,second]
  rw [← diagonal_basis ι base na nb,← eq,conjugate_special]

end ACSP.Hermitian.Form
