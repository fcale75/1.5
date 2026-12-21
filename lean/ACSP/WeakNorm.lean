import ACSP.NormParameters

/-!
# Weak approximation for norm one from additive approximation

Choose two parameters in each local algebra. On tuples of units the
formulas are continuous. Approximate the two tuples independently in
the underlying rational vector space.
-/
namespace ACSP.Hermitian
open Filter Topology

theorem ratio_continuous {A : Type*} [NormedRing A] [CompleteSpace A] [StarRing A]
    [ContinuousStar A] {y : A} (hy : IsUnit y) : ContinuousAt ratio y :=
  continuous_star.continuousAt.mul (NormedRing.inverse_continuousAt hy.unit)

variable {I D : Type*} [Nonempty I] [DivisionRing D] [StarRing D]
    {A : I → Type*} [∀ i, NormedRing (A i)] [∀ i, CompleteSpace (A i)]
    [∀ i, StarRing (A i)] [∀ i, CharZero (A i)] [∀ i, ContinuousStar (A i)]
    {f : D →+* ∀ i, A i}
    (dense : DenseRange f) (st : ∀ x, f (star x) = star (f x))
    (comm : ∀ x : D, Commute x (star x)) (nontriv : ∃ x : D, star x ≠ x)
    (localComm : ∀ i, ∀ x : A i, Commute x (star x))
    (scalar : ∀ i, ∀ x : A i, x * star x ≠ 0 → IsUnit (x * star x))

include dense st comm nontriv localComm scalar in
theorem weak_norm_one : WeakNormOne f := by
  intro u hu W hW
  obtain ⟨a,ha⟩ := nontriv
  let z := star a - a
  have nz : IsUnit z := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha)
  have sz : star z = -z := by simp [z]
  let F := fun i => (Pi.evalRingHom A i).comp f
  have eq (i : I) (x : D) : F i (star x) = star (F i x) := congrFun (st x) i
  choose y w hy hw act using fun i => parameters (localComm i) (scalar i)
    (nz.map (F i)) ((eq i z).symm.trans (by rw [sz,map_neg])) (show u i * star (u i) = 1 from
      congrFun hu i)
  let X := (∀ i, A i) × (∀ i, A i)
  let R := fun p : X => fun i => ratio (p.1 i) * ratio (p.2 i)
  have ct : ContinuousAt R (y,w) := by
    apply continuousAt_pi.mpr
    intro i
    exact ((ratio_continuous (hy i)).comp (x := (y,w))
      ((continuous_apply i).comp continuous_fst).continuousAt).mul
      ((ratio_continuous (hw i)).comp (x := (y,w)) ((continuous_apply i).comp continuous_snd).continuousAt)
  have h := ct.tendsto
  rw [show R (y,w) = u from funext act] at h
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have ly : ∀ᶠ p : X in 𝓝 (y,w), p.1 i ≠ 0 :=
    (((continuous_apply i).comp continuous_fst).tendsto (y,w)).eventually_ne (hy i).ne_zero
  have lw : ∀ᶠ p : X in 𝓝 (y,w), p.2 i ≠ 0 :=
    (((continuous_apply i).comp continuous_snd).tendsto (y,w)).eventually_ne (hw i).ne_zero
  obtain ⟨_,⟨⟨nd,nb⟩,mem⟩,⟨d,b⟩,rfl⟩ := mem_closure_iff_nhds.mp
    (dense.prodMap dense (y,w)) _ (inter_mem (ly.and lw) (h hW))
  have hd : d ≠ 0 := by
    intro e
    exact nd (show f d i = 0 by rw [e,map_zero]; rfl)
  have hb : b ≠ 0 := by
    intro e
    exact nb (show f b i = 0 by rw [e,map_zero]; rfl)
  refine ⟨_,sign_unit comm hd hb,?_⟩
  have same : f (star d * d⁻¹ * (star b * b⁻¹)) = R (f d,f b) := by
    ext j
    change F j _ = ratio (F j d) * ratio (F j b)
    rw [map_mul,mapped_ratio _ (eq j) hd,mapped_ratio _ (eq j) hb]
  rw [same]
  exact mem

include dense st comm nontriv localComm scalar in
theorem approximate_norm [TopologicalSpace D] [Finite I]
    (P : I → Type*) [∀ i, NontriviallyNormedField (P i)] [∀ i, CharZero (P i)]
    [∀ i, NormedAlgebra (P i) (A i)] (emb : IsInducing f) : NormApproximation D :=
  norm_approximation emb st (local_product (fun i => local_norm (P i) (A i)))
    (weak_norm_one dense st comm nontriv localComm scalar)

end ACSP.Hermitian
