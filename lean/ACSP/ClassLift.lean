import ACSP.TraceBasis
import ACSP.JointSystem

/-!
# Simultaneous lifting on the definite double quotient

Index the operator family by the disjoint union of the inert primes
and the elements of the prescribed principal groups. The joint
eigenbasis in characteristic zero is a classical input. One index
works for every prescribed character and every inert prime.
-/
namespace ACSP.ClassSet.TraceBasis
open Hecke OddDivision Module
noncomputable section
variable {A k G Q T D : Type} [Group A] [Group G] [TopologicalSpace G] [Field k] [Group T]
    {Γ U : Subgroup A} {S : Q → Finset A} {frob : Q → G}
    (H : TraceBasis k Γ U S frob) {e : T →* A} {z : T → k} {x : A → k}

def Joint (s : D → A) (lam : H.I → D → order H.K) : Prop :=
  ∀ i d, translate H.K Γ U (s d) (H.B i) = (lam i d).val • H.B i

theorem select (ex : Extends e Γ U z x) (nz : z 1 ≠ 0)
    (good : Set Q) (kill : ∀ q ∈ good, neighbors k (S q) x = 0)
    (s : D → A) (norm : ∀ d, s d ∈ Subgroup.normalizer (U : Set A))
    (lam : H.I → D → order H.K) (joint : H.Joint s lam)
    (a : D → k) (char : ∀ d, right k (s d) x = a d • x) :
    ∃ i : H.I, (∀ q ∈ good, H.σ (H.trace i q) = 0) ∧ ∀ d, H.σ (lam i d) = a d := by
  have _ := H.finite
  have _ := Module.Finite.finite_basis H.B
  have _ := fraction H.K
  obtain ⟨w,hw⟩ := lift H.σ H.surj x (Γ := Γ) (U := U)
    (fun _ h _ m => ex.invariant h m)
  let ι := algebraMap (order H.K) H.K
  let L := Classes Γ U → order H.K
  let U₀ : good ⊕ D → L →ₗ[order H.K] L := Sum.elim
    (fun q => hecke _ Γ U (S q.val)) (fun d => translate _ Γ U (s d))
  let u : good ⊕ D → (A → k) →ₗ[k] A → k := Sum.elim
    (fun q => neighbors _ (S q.val)) (fun d => (right k (s d)).toLinearMap)
  let v : good ⊕ D → k := Sum.elim (fun _ => 0) a
  let ev : H.I → good ⊕ D → order H.K := fun i =>
    Sum.elim (fun q => H.trace i q.val) (lam i)
  let red := reduce H.σ Γ U
  have reduce' (q) (y : L) : red (U₀ q y) = u q (red y) := by
    cases q with
    | inl q => exact reduce_hecke _ (H.reps q.val) y
    | inr d => exact reduce_translate _ (norm d) y
  have eigen (i q) (y : L) :
      integral_coord H.B (order H.K) i (U₀ q y) =
        ι (ev i q) * integral_coord H.B (order H.K) i y := by
    unfold integral_coord
    rw [LinearMap.comp_apply,LinearMap.comp_apply]
    cases q with
    | inl q =>
      change H.B.coord i (coefficients ι (hecke (order H.K) Γ U (S q.val) y)) = _
      rw [coefficients_hecke]
      exact eigen_coord H.B _ (fun l => (H.trace l q.val).val) (fun l => H.eigen l q.val) i _
    | inr d =>
      change H.B.coord i (coefficients ι (translate (order H.K) Γ U (s d) y)) = _
      rw [coefficients_translate]
      exact eigen_coord H.B _ (fun l => (lam l d).val) (fun l => joint l d) i _
  have nonzero : red w ≠ 0 := by
    rw [show red w = x from hw]
    intro zero
    exact nz ((ex.restrict 1).symm.trans (congrFun zero _))
  have eigen' (q) : u q (red w) = v q • red w := by
    rw [show red w = x from hw]
    cases q with
    | inl q =>
      change neighbors k (S q.val) x = (0:k) • x
      rw [kill _ q.property,zero_smul]
    | inr d => exact char d
  obtain ⟨i,_,eq⟩ := joint_system H.σ H.surj ι red U₀ u reduce'
    (integral_coord H.B (order H.K)) ev eigen (separates H.B) w nonzero v eigen'
  exact ⟨i,fun q h => eq (.inl ⟨q,h⟩),fun d => eq (.inr d)⟩

end
end ACSP.ClassSet.TraceBasis
