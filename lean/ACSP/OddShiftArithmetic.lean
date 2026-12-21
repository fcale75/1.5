import ACSP.OppositeShift
import ACSP.OddShiftTrace

/-! # The signed translate identity implies the arithmetic condition in Lemma 4.8

Work over the residue field itself. For a principal translation of odd order
take its cyclic image W, pair each character with its inverse, and use the
two copies of W indexed by the signs. This realizes the abstract two-sign
argument without assuming any Galois representation. -/
namespace ACSP.ClassSet
open DoubleCoset Module Hecke Matrix Picard
noncomputable section
variable {k I A T G : Type} [Field k] [CharP k 2] [Group A] [Group T] [Group G]
    {e : T →* A} {i : G →* T} {u : T} {Γ U : Subgroup A} {ε : A → Bool}
    {n : ℕ}
namespace OddShift

local notation "V" => Classes Γ U → k
local notation "P" => translate k Γ U (e u)
local notation "red" => reduce (RingHom.id k) Γ U

set_option maxHeartbeats 1800000 in
theorem Opposite.arithmetic [IsAlgClosed k] [Finite (Classes Γ U)]
    (h : Opposite k e i u Γ U ε) (sgn : Sign e Γ ε) (apart : ∀ g, u*i g = i g*u)
    (ha : e u ∈ Subgroup.normalizer (U : Set A)) (odd : Odd n) (hn : (e u)^n ∈ U) :
    Arithmetic k e i u Γ U ε := by
  classical
  have per : P ^ n = 1 := LinearMap.ext (translate_period ha hn)
  obtain ⟨J,fin,B,c,hc,eig⟩ := diagonalize P odd per
  let W := ↥(Subgroup.zpowers c)
  have : Finite W := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,odd.pos,hc⟩).finite_zpowers
  choose m hm using exponent c odd hc
  let Q := W × C2
  let T₀ (q : Q) := P ^ m q.1 + P ^ m q.1⁻¹
  let a (j : J) (q : Q) := (pair c j q.1).val.trace
  have val (j : J) (q : Q) : T₀ q (B j) = a j q • B j := by
    have ev : Module.End.HasEigenvector P (c j).val (B j) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (eig j),B.ne_zero j⟩
    have eq (w : W) : (c j).val ^ m w = (w.val j).val := by
      rw [← Units.val_pow_eq_pow_val,← Pi.pow_apply,hm]
    unfold T₀
    rw [LinearMap.add_apply,ev.pow_apply,ev.pow_apply,eq,eq,
      ← add_smul,show a j q = _ from pair_trace c j q.1]
  choose S supp agree using fun q : Q =>
    h.symmetric sgn apart ha (bit q.2) (m q.1) (m q.1⁻¹)
  let D : Systems (RingHom.id k) (algebraMap k k) red (fun q => neighbors k (S q)) J W := {
    T := T₀
    reduce := fun q v => (agree q v).symm
    coord := fun j => B.coord j
    eig := a
    eigen := fun j q => eigen_coord B (T₀ q) (fun l => a l q) (fun l => val l q) j
    sep := fun v hv => B.ext_elem fun j => by rw [map_zero,Finsupp.zero_apply]; exact hv j
    inertia := pair c
    odd := fun j w => ⟨n,odd,period_pair c odd hc j w⟩
    frobenius := fun j w => ⟨(w,1),rfl⟩ }
  let sign : Q → Bool := fun q => bit q.2
  refine ⟨k,k,(V),Q,J,W,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,fin,inferInstance,inferInstance,RingHom.id k,red,S,sign,D,
    P,B,lift _ Function.surjective_id,reduce_translate _ ha,?_,?_,?_,?_,?_,?_⟩
  · intro j sc z
    have eq := pair_scalar c odd hc j sc
    change B.coord j (P z) = B.coord j z
    rw [eigen_coord B P (fun l => (c l).val) eig,eq,Units.val_one,one_mul]
  · exact fun q x hx => (supp q x hx).unit
  · exact fun q g x hx => (supp q x hx).split g
  · exact fun q x hx => (supp q x hx).sign
  · intro l j
    change B.coord l (B j) = _
    rw [Basis.coord_apply,Basis.repr_self_apply]
    simp [eq_comm]
  intro d _
  refine ⟨Q,W,inferInstance,inferInstance,inferInstance,inferInstance,⟨{
    frob := id
    unram := MonoidHom.fst W C2
    epsilon := sign
    mult := fun x y => bit_mul x.2 y.2
    at_prime := fun _ => rfl
    ramified := ⟨(1,Multiplicative.ofAdd 1),rfl,by change bit (Multiplicative.ofAdd 1) = true; decide⟩
    chebotarev := fun q => ⟨q,IsConj.refl _⟩
    traces := ?_ }⟩⟩
  intro q q' conj j
  have eq : q.1 = q'.1 := isConj_iff_eq.mp conj
  refine ⟨0,rfl,?_⟩
  change (pair c j q'.1).val.trace - (pair c j q.1).val.trace = d*0
  rw [eq,sub_self,mul_zero]

end OddShift
end
end ACSP.ClassSet
