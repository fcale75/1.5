import ACSP.CyclicHecke

/-! # Using the adjusted operators in the two-sign comparison -/
namespace ACSP.ClassSet
open DoubleCoset OddDivision Module Hecke
noncomputable section
variable {A k K G T Q I : Type} [Group A] [Field k] [CharP k 2]
    [NormedField K] [IsUltrametricDist K] [CharZero K] [Group T] [Group G]
    {Γ U : Subgroup A} {e : T →* A} {i : G →* T} {u : T} {ε : A → Bool}
    {n : ℕ}

theorem adjusted_arithmetic [Finite (Classes Γ U)]
    (sgn : Sign e Γ ε) (apart : ∀ g, u*i g = i g*u)
    (ha : e u ∈ Subgroup.normalizer (U : Set A)) (odd : Odd n) (hn : e u ^ n ∈ U)
    (P : GaloisFamily K I Q) (σ : order K →+* k) (surj : Function.Surjective σ)
    (S : Q → Finset A) (reps : ∀ q, Representatives U (S q))
    (away : ∀ q, ∀ d ∈ S q, d*e u = e u*d)
    (awayP : ∀ q g, ∀ d ∈ S q, d*e (i g) = e (i g)*d)
    (same : ∀ q, ∀ d ∈ S q, ε d = P.sign q)
    (B : Basis I K (Classes Γ U → K))
    {b : order K} (ib : b * (n : order K) = 1)
    (eigen : ∀ l q, adjusted Γ U (e u) n b.val (S q) (B l) = (P.eig l q).val • B l)
    (fix : ∀ l, P.Scalar l → translate K Γ U (e u) (B l) = B l) :
    Arithmetic k e i u Γ U ε := by
  classical
  have _ := fraction K
  have fi := Module.Finite.finite_basis B
  choose S' sub eq using fun q => adjusted_reduce σ ha odd hn ib (reps q) Γ
  obtain ⟨B',z,hz,rescale⟩ := integral_basis B (order K)
  have eig (l q) := rescale l _ _ (eigen l q)
  have fixed (l) (sc : P.Scalar l) : translate K Γ U (e u) (B' l) = B' l := by
    simpa only [one_smul] using rescale l (translate K Γ U (e u)) 1
      (by rw [one_smul]; exact fix l sc)
  let D : Systems σ (algebraMap (order K) K) (reduce σ Γ U)
      (fun q => neighbors k (S' q)) I P.wild := {
    T := fun q => adjusted Γ U (e u) n b (S q)
    reduce := eq
    coord := integral_coord B' (order K)
    eig := P.eig
    eigen := by
      intro l q v
      unfold integral_coord
      rw [LinearMap.comp_apply,LinearMap.comp_apply,adjusted_coefficients]
      exact eigen_coord B' _ (fun j => (P.eig j q).val) (fun j => eig j q) l _
    sep := separates B'
    inertia := P.inertia
    odd := P.order_odd
    frobenius := P.hit σ }
  refine ⟨order K,K,Classes Γ U → order K,Q,I,P.wild,_,inferInstance,_,_,fraction K,_,_,fi,_,_,
    σ,reduce σ Γ U,S',P.sign,D,translate (order K) Γ U (e u),z,
    lift σ surj,reduce_translate σ ha,?_,?_,?_,?_,dual B' z hz,P.all_precisions D rfl⟩
  · intro l sc v
    change B'.coord l (coefficients (algebraMap (order K) K) (translate (order K) Γ U (e u) v)) =
      B'.coord l (coefficients (algebraMap (order K) K) v)
    rw [coefficients_translate]
    apply fixed_coord B' (fun q => adjusted Γ U (e u) n b.val (S q))
      (fun j q => (P.eig j q).val) eig _
      (fun q w => adjusted_commute (reps q) ha (away q) w n b.val)
    intro j h
    exact fixed j (P.scalar_of_same σ (fun q => congrArg σ (Subtype.ext (congrFun h q))) sc)
  · intro q x hx
    obtain ⟨d,hd,m,rfl⟩ := sub q x hx
    exact (Commute.mul_left (show Commute d (e u) from away q d hd)
      ((Commute.refl (e u)).pow_left m)).eq
  · intro q g x hx
    obtain ⟨d,hd,m,rfl⟩ := sub q x hx
    have com : Commute (e u) (e (i g)) := by
      change e u * e (i g) = e (i g) * e u
      rw [← map_mul,apart, map_mul]
    exact (Commute.mul_left (show Commute d (e (i g)) from awayP q g d hd) (com.pow_left m)).eq
  · intro q x hx
    obtain ⟨d,hd,m,rfl⟩ := sub q x hx
    rw [sgn.mul,same q d hd,← map_pow,sgn.normOne,Bool.xor_false]

end
end ACSP.ClassSet
