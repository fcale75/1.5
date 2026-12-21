import ACSP.HamiltonLocalProduct
import ACSP.TowerProduct

/-! # A countable product of quadratic quotients from a single odd tower -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter Kernel OddTower
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
    [CharZero D] {R : Type} [Group R] {k : Type} [Field k] [CharP k 2]
    {S : Choices B d} {i : I} {v : OddPlace F} {ρ : R →* (FiniteIsometries.groups B d).H}
local notation "L" => FiniteIsometries.groups B d
local notation "P" => FieldAt v

omit [DecidableEq I] [CharP k 2] in
theorem test_infinite {K : Type} [NontriviallyNormedField K] [ProperSpace K]
    {O : Subring K} (ring : Sp.Parameter.Integral O) (i : I) :
    ¬ Module.Finite k (Test k I K) := by
  intro fin
  let b := Module.finBasis k (Test k I K)
  have : NeBot (𝓝[≠] (0 : I → K)) := OddProduct.punctured i
  have near : ∀ᶠ x in 𝓝[≠] (0 : I → K), ∀ j, (b j).val x = (b j).val 0 :=
    eventually_all.mpr fun j => ((b j).property.1.eventually_eq 0).filter_mono nhdsWithin_le_nhds
  have punct : ∀ᶠ x in 𝓝[≠] (0 : I → K), x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x,nx,hx⟩ := (punct.and near).exists
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp nx
  obtain ⟨t,big⟩ := NormedField.exists_lt_norm K 1
  have nt : t ≠ 0 := by intro h; rw [h,norm_zero] at big; exact (not_lt_of_ge zero_le_one) big
  let a := t / x j
  let e : (I → K) ≃ₜ (I → K) := Homeomorph.smulOfNeZero a (div_ne_zero nt hj)
  obtain ⟨φ,hφ⟩ := ring.exists_ball k I
  let f : Test k I K := ⟨φ.val ∘ e,φ.property.1.comp_continuous e.continuous,
    e.isCompact_preimage.mpr φ.property.2⟩
  have eq : (LinearMap.proj x).comp (Weil.testFunctions k (I → K)).subtype =
      (LinearMap.proj 0).comp (Weil.testFunctions k (I → K)).subtype := b.ext hx
  have he : φ.val (a • x) = φ.val (a • (0 : I → K)) := LinearMap.congr_fun eq f
  rw [smul_zero,hφ.one,hφ.2 _ (by
    intro all
    have m : t / x j * x j ∈ O := all j
    rw [div_mul_cancel₀ _ hj] at m
    exact big.not_ge (ring.bounded _ m))] at he
  exact zero_ne_one he

variable [Group.FG (lattice ρ (S.level i))] {dense : DenseRange ρ}

set_option maxHeartbeats 550000 in
theorem Choices.containsWeil.quadratic (h : S.containsWeil i v ρ k dense) :
    let e := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) (ZMod 2)
      (S.tower i v).levels dense ((S.product i).continuous_w v (S.place v).pr)
      ((S.product i).onto_w v)
    let π := p ρ (S.level i)
    let U := outside (S.level i) ((S.product i).w v)
    ∃ f : ℕ → S.towerHOne i v ρ (ZMod 2),
      LinearIndependent (ZMod 2) (fun j => OddTower.project (k := ZMod 2) π U (e (f j))) ∧
      Function.Surjective ((OddTower.coordinates π U (fun j => e (f j))).comp
        (mixedCommutators π).subtype) := by
  intro e π U
  let e' := place_tower ρ (S.level i) (S.compact_level i) ((S.product i).w v) k
    (S.tower i v).levels dense ((S.product i).continuous_w v (S.place v).pr)
    ((S.product i).onto_w v)
  have := compact_kernel ρ (S.level i) (S.compact_level i)
  obtain ⟨j,_,inj,_⟩ := h
  have ring := OddProduct.ring (S.tower i v) (S.theta i v) (S.integral i v)
  obtain ⟨χ,li,sur⟩ := tower_product (p := π) (U := U) 2 (e'.toLinearMap.comp j) inj
    (test_infinite ring i)
  choose f hf using fun n => e.surjective (χ n)
  have eq : (fun n => e (f n)) = χ := funext hf
  refine ⟨f,?_,?_⟩
  · simp only [hf]; exact li
  · rw [eq]; exact sur

end
end ACSP.Arithmetic.HamiltonSplit

