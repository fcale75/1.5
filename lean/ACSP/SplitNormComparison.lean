import ACSP.SplitTracePrecision

/-! # The comparison at a split place using only cuspidal traces

It suffices to have the eigenvalue equation after taking left differences.
A form factoring through the reduced norm then satisfies it with any trace.
-/
namespace ACSP.ClassSet
open DoubleCoset Hecke OddDivision Module
noncomputable section
variable {A T K k I Q : Type} [Group A] [Group T]
    [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Field k] [CharP k 2] {Γ U : Subgroup A}
    {e : T →* A} {P : GaloisFamily K I Q} {S : Q → Finset A}
local notation "C" => Classes Γ U
local notation "R" => order K
local notation "ι" => algebraMap (order K) K

def classDiff (Γ U : Subgroup A) (K : Type) [Field K] (a : A) :
    (Classes Γ U → K) →ₗ[K] A → K :=
  (leftDiff K a).comp (LinearMap.funLeft K K (mk Γ U))

def EigenModNorm (e : T →* A) (P : GaloisFamily K I Q) (S : Q → Finset A)
    (B : I → Classes Γ U → K) : Prop :=
  ∀ i q t, classDiff Γ U K (e t) (hecke K Γ U (S q) (B i)) =
    (P.eig i q).val • classDiff Γ U K (e t) (B i)

omit [IsUltrametricDist K] [CharZero K] in
theorem classDiff_hecke {S : Finset A} (rep : Representatives U S) (a : A) (f : C → K) :
    classDiff Γ U K a (hecke K Γ U S f) = neighbors K S (classDiff Γ U K a f) := by
  have h : hecke K Γ U S f ∘ mk Γ U = neighbors K S (f ∘ mk Γ U) :=
    funext (hecke_apply rep f)
  change leftDiff K a (hecke K Γ U S f ∘ mk Γ U) = _
  rw [h,leftDiff_sum]
  rfl

omit [CharZero K] [CharP k 2] in
theorem classDiff_reduce (σ : R →+* k) (a : A) (v w : C → R)
    (eq : classDiff Γ U K a (coefficients ι v) = classDiff Γ U K a (coefficients ι w)) :
    leftDiff k a (reduce σ Γ U v) = leftDiff k a (reduce σ Γ U w) := by
  have _ := fraction K
  funext x
  have h : v (mk Γ U (a*x)) - v (mk Γ U x) = w (mk Γ U (a*x)) - w (mk Γ U x) := by
    apply IsFractionRing.injective (R) K
    rw [map_sub,map_sub]
    exact congrFun eq x
  change σ (v (mk Γ U (a*x))) - σ (v (mk Γ U x)) =
    σ (w (mk Γ U (a*x))) - σ (w (mk Γ U x))
  rw [← map_sub,← map_sub,h]

variable [Fintype I] {B : I → Classes Γ U → K}

omit [CharZero K] in
theorem EigenModNorm.sum (h : EigenModNorm e P S (Γ := Γ) (U := U) B)
    (q : Q) (t : T) (a : I → K) :
    classDiff Γ U K (e t) (hecke K Γ U (S q) (∑ i, a i • B i)) =
      classDiff Γ U K (e t) (∑ i, (P.eig i q).val • (a i • B i)) := by
  unfold EigenModNorm at h
  simp only [map_sum,map_smul,h]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

variable [Finite (Classes Γ U)]
theorem EigenModNorm.paired (σ : R →+* k) (rep : ∀ q, Representatives U (S q))
    (B : Basis I K (C → K)) (h : EigenModNorm e P S (Γ := Γ) (U := U) B)
    (v : C → R) (q : Q) :
    ∃ q', P.sign q' = !(P.sign q) ∧ ∀ t,
      leftDiff k (e t) (neighbors k (S q') (reduce σ Γ U v)) =
        leftDiff k (e t) (neighbors k (S q) (reduce σ Γ U v)) := by
  let y := coefficients ι v
  let a := B.repr y
  let f (i : I) := a i • B i
  obtain ⟨q',sg,w,zero,eq⟩ := P.integral_difference σ f q
  have lift : coefficients ι w = (∑ i, (P.eig i q').val • f i) -
      (∑ i, (P.eig i q).val • f i) := by
    funext c
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [sub_mul,Finset.sum_sub_distrib] using! eq c
  refine ⟨q',sg,fun t => ?_⟩
  have zw : reduce σ Γ U w = 0 := funext fun x => zero (mk Γ U x)
  rw [← reduce_hecke σ (rep q'),← reduce_hecke σ (rep q),← sub_eq_zero,
      ← map_sub,← map_sub,← show leftDiff k (e t) (reduce σ Γ U w) = 0 from by rw [zw,map_zero]]
  apply classDiff_reduce
  rw [map_sub,coefficients_hecke,coefficients_hecke,lift,map_sub,map_sub]
  rw [← B.sum_repr (coefficients ι v),h.sum,h.sum]

end
end ACSP.ClassSet
