import ACSP.ContinuousTraces

/-!
# A second prime on the definite class set

The classical inputs are the full simultaneous Hecke eigenbasis,
its integral Galois representations and Chebotarev after deleting
any one prime. Hecke comparison is required on the given function
only, before projection to a system of eigenvalues.
-/
namespace ACSP.ClassSet
open Hecke OddDivision Module Matrix
noncomputable section
variable {A k G Q T : Type} [Group A] [Group G] [TopologicalSpace G] [Field k]
    {Γ U : Subgroup A} {S : Q → Finset A} {frob : Q → G}

structure TraceBasis (k : Type) [Field k] (Γ U : Subgroup A) (S : Q → Finset A)
    (frob : Q → G) where
  finite : Finite (Classes Γ U)
  reps : ∀ q, Representatives U (S q)
  dense : ∀ q, Dense {g | ∃ r, r ≠ q ∧ IsConj g (frob r)}
  K : Type
  [field : NormedField K]
  [ultra : IsUltrametricDist K]
  [zero : CharZero K]
  σ : order K →+* k
  surj : Function.Surjective σ
  I : Type
  B : Basis I K (Classes Γ U → K)
  ρ : I → G →* (Matrix (Fin 2) (Fin 2) (order K))ˣ
  ct : ∀ i a b, Continuous (fun g => (ρ i g).val a b)
  eigen : ∀ i q, hecke K Γ U (S q) (B i) = (ρ i (frob q)).val.trace.val • B i

attribute [instance] TraceBasis.field TraceBasis.ultra TraceBasis.zero

namespace TraceBasis
variable (H : TraceBasis k Γ U S frob)

def trace (i : H.I) (q : Q) : order H.K := (H.ρ i (frob q)).val.trace

include H in
theorem matching [CharP k 2] [Group T] {e : T →* A} {z : T → k} {x : A → k}
    (ex : Extends e Γ U z x) (q : Q) :
    ∃ r, r ≠ q ∧ neighbors k (S q) x = neighbors k (S r) x := by
  have _ := H.finite
  have _ := Module.Finite.finite_basis H.B
  obtain ⟨w,hw⟩ := lift H.σ H.surj x (Γ := Γ) (U := U)
    (fun _ h _ m => ex.invariant h m)
  let y := fun q => hecke (order H.K) Γ U (S q) w
  obtain ⟨r,nr,eq⟩ := nearby_traces H.σ frob H.ρ H.ct H.B
    (fun q => hecke H.K Γ U (S q)) H.eigen
    (coefficients (algebraMap (order H.K) H.K) w) y
    (fun q => coefficients_hecke _ _ _) q (H.dense q)
  refine ⟨r,nr,?_⟩
  rw [← hw,← reduce_hecke _ (H.reps q),← reduce_hecke _ (H.reps r)]
  exact funext fun a => (eq (DoubleCoset.mk Γ U a)).symm

end TraceBasis
end
end ACSP.ClassSet
