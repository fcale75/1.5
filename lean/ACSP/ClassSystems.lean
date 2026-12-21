import ACSP.ClassBasis
import ACSP.ScalarSystem

/-!
# The integral Hecke system on a double quotient

The eigenvectors are characteristic-zero class functions. Only their
Hecke eigenvalues must be matched to Frobenius traces. The local
depth statement concerns these eigenvectors themselves.
-/
namespace ACSP.ClassSet
open Module Hecke OddDivision
noncomputable section

variable {K k A Q I : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    [Group A] [Field k] [CharP k 2] [Finite I]
    {Γ U : Subgroup A} (P : GaloisFamily K I Q) (σ : order K →+* k)
    (S : Q → Finset A) (reps : ∀ q, Representatives U (S q))
    (B : Basis I K (Classes Γ U → K))
    (eigen : ∀ i q, hecke K Γ U (S q) (B i) = (P.eig i q).val • B i)

def systems : Systems σ (algebraMap (order K) K) (reduce σ Γ U)
    (fun q => neighbors k (S q)) I P.wild where
  T q := hecke (order K) Γ U (S q)
  reduce q := reduce_hecke σ (reps q)
  coord := integral_coord B (order K)
  eig := P.eig
  eigen i q z := by
    unfold integral_coord
    rw [LinearMap.comp_apply,LinearMap.comp_apply,coefficients_hecke]
    exact eigen_coord B _ (fun l => (P.eig l q).val) (fun l => eigen l q) i _
  sep := by
    have _ := fraction K
    exact separates B
  inertia := P.inertia
  odd := P.order_odd
  frobenius := P.hit σ

theorem depth {a : A} (ha : a ∈ Subgroup.normalizer (U : Set A))
    (away : ∀ q, ∀ d ∈ S q, d*a = a*d)
    (fix : ∀ i, P.Scalar i → translate K Γ U a (B i) = B i) :
    ScalarDepth (systems P σ S reps B eigen) (translate (order K) Γ U a) := by
  intro i sc z
  change B.coord i (coefficients (algebraMap (order K) K) (translate (order K) Γ U a z)) =
    B.coord i (coefficients (algebraMap (order K) K) z)
  rw [coefficients_translate]
  apply fixed_coord B (fun q => hecke K Γ U (S q)) (fun l q => (P.eig l q).val)
    eigen _ (fun q => commute_class (reps q) ha (away q))
  intro j eq
  apply fix j
  exact P.scalar_of_same σ (fun q => congrArg σ (Subtype.ext (congrFun eq q))) sc

end
end ACSP.ClassSet
