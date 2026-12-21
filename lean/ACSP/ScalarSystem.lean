import ACSP.GaloisPrecision

/-!
# Scalar wild inertia depends only on the residual system

One Frobenius element suffices simultaneously for two indices and
one wild inertia element. A scalar matrix in dimension two has trace
zero modulo 2. On the other index the odd-order calculation then
forces the matrix to be scalar even before reduction.
-/
namespace ACSP.Hecke.GaloisFamily
open Matrix OddDivision
noncomputable section

variable {K I Q k : Type} [NormedField K] [IsUltrametricDist K]
    (P : GaloisFamily K I Q)

def Scalar (i : I) : Prop :=
  ∀ w, ∃ d : order K, (P.inertia i w).val = d • (1 : Matrix (Fin 2) (Fin 2) (order K))

variable [CharZero K] [Field k] [CharP k 2] [Finite I] (σ : order K →+* k)

theorem same_trace {i j : I} (eq : ∀ q, σ (P.eig i q) = σ (P.eig j q)) (w : P.wild) :
    σ (P.inertia i w).val.trace = σ (P.inertia j w).val.trace := by
  obtain ⟨q,hq⟩ := P.hit_all σ w
  rw [← hq,← hq,eq]

theorem scalar_of_same {i j : I} (eq : ∀ q, σ (P.eig i q) = σ (P.eig j q))
    (sc : P.Scalar i) : P.Scalar j := by
  intro w
  apply Inertia.scalar_of_odd_order σ _ _ (P.order_odd j w)
  obtain ⟨d,h⟩ := sc w
  rw [← P.same_trace σ eq,h,trace_fin_two,Matrix.smul_apply,Matrix.smul_apply,one_apply_eq,one_apply_eq,
      smul_eq_mul,mul_one,← two_mul,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]

end
end ACSP.Hecke.GaloisFamily
