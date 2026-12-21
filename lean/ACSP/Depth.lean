import ACSP.IntegralLevi

/-!
# The groups at depth m in the split unitary factors

If X is integral, (1+t^m X)^t is one modulo t^(m+1).
Thus these powers tend to one in every compact subgroup with a
faithful continuous realization of this form. Every finite continuous
quotient has order invertible in the coefficient field.
-/
namespace ACSP.Depth
open Matrix Sp Shear Frequency Filter Topology
open scoped Matrix

theorem power {A : Type*} [CommRing A] {J : Type*} [Fintype J] [DecidableEq J] (b : A) (X : Matrix J J A) (n : ℕ) :
    ∃ Y : Matrix J J A, (1 + b • X)^n = 1 + b • ((n : A) • X + b • Y) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨Y,e⟩ := ih
    refine ⟨Y + ((n : A) • X + b • Y) * X,?_⟩
    rw [pow_succ,e,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.smul_mul,Nat.cast_succ,add_smul,one_smul]
    simp only [smul_add,Matrix.add_mul,Matrix.smul_mul]
    abel

theorem deeper {A : Type*} [CommRing A] {J : Type*} [Fintype J] [DecidableEq J] (t m : ℕ) (X : Matrix J J A) :
    ∃ Y : Matrix J J A, (1 + (t:A)^(m+1) • X)^t = 1 + (t:A)^(m+2) • Y := by
  obtain ⟨Y,eq⟩ := power ((t:A)^(m+1)) X t
  refine ⟨X + (t:A)^m • Y,?_⟩
  rw [eq,pow_succ _ (m+1),mul_smul,smul_add (t:A),← mul_smul (t:A) ((t:A)^m),← pow_succ']

variable {P k L I : Type*} [Field P] [Field k] [Group L]
    {t n : ℕ} {O : Subring P}

theorem raise {X : Mat P} (int : X ∈ integralMatrices O) (m : ℕ) :
    ∃ Y ∈ integralMatrices O, g (t:P) n X ^ (t^m) = g (t:P) (n+m) Y := by
  induction m with
  | zero => exact ⟨X,int,by simp⟩
  | succ m ih =>
    obtain ⟨_,⟨B,rfl⟩,e⟩ := ih
    obtain ⟨C,res⟩ := deeper t (n+m) B
    refine ⟨_,⟨C,rfl⟩,?_⟩
    have changeRing (r : ℕ) (A : Mat O) :
        O.subtype.mapMatrix (1 + (t:O)^(r+1) • A) =
          g (t:P) r (O.subtype.mapMatrix A) := by
      unfold g
      rw [map_add,map_one]
      congr 1
    rw [pow_succ t,pow_mul,e,← changeRing,← map_pow,res]
    exact changeRing (n+m+1) C

variable [TopologicalSpace P] [TopologicalSpace L]

/-- A compact group of matrices congruent to one at depth n+1.
The index i ranges over all places above t. -/
structure Level (O : Subring P) (I : Type*) (t n : ℕ) (L : Type*) [Group L]
    [TopologicalSpace L] where
  val : I → L →* Mat P
  inj : Function.Injective (fun h i => val i h)
  cont : ∀ i, Continuous (val i)
  Y : L → I → Mat P
  integral : ∀ h i, Y h i ∈ integralMatrices O
  formula : ∀ h i, val i h = g (t:P) n (Y h i)

namespace Level
variable (D : Level O I t n L) [CompactSpace L] [IsTopologicalRing P] [T2Space P]
    [CompactSpace O]

include D in
theorem contract (lim : Tendsto (fun m : ℕ => (t:P)^m) atTop (𝓝 0)) (h : L) :
    Tendsto (fun m : ℕ => h^(t^m)) atTop (𝓝 1) := by
  have cont : Continuous (fun h i => D.val i h) := continuous_pi D.cont
  apply (cont.isClosedEmbedding D.inj).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun m : ℕ => D.val i (h^(t^m))) atTop (𝓝 (D.val i 1))
  rw [map_one,tendsto_nhds]
  intro U op one
  have large : Tendsto (fun m => n + m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m n) tendsto_id
  filter_upwards [large.eventually (Shear.stabilizer lim (integral_compact O) op one)] with m good
  obtain ⟨Y,hY,e⟩ := raise (t := t) (n := n) (D.integral h i) m
  change D.val i (h^(t^m)) ∈ U
  rw [map_pow,D.formula,e]
  exact good Y hY

include D in
theorem orders [IsTopologicalGroup L] (tk : (t:k) ≠ 0)
    (lim : Tendsto (fun m : ℕ => (t:P)^m) atTop (𝓝 0)) (N : OpenNormalSubgroup L) :
    (Nat.card (L ⧸ N.toOpenSubgroup.toSubgroup) : k) ≠ 0 := by
  let H := N.toOpenSubgroup.toSubgroup
  have : H.Normal := N.isNormal'
  have : Finite (L ⧸ H) := H.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  apply order_unit
  intro b
  obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective H b
  obtain ⟨m,hm⟩ := ((D.contract lim h).eventually
    (N.toOpenSubgroup.isOpen.eventually_mem H.one_mem)).exists
  refine ⟨t^m,by rw [Nat.cast_pow]; exact pow_ne_zero _ tk,?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hm

end Level
end ACSP.Depth

