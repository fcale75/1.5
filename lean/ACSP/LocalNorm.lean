import Mathlib.Algebra.Star.Pi
import ACSP.LocalPower
import ACSP.NormalizeDirection

/-!
# Local corrections to the length of a vector

In a complete algebra take the square root near one. For a self-adjoint
element the root is self-adjoint by uniqueness. The inverse of this
root corrects the length. Different factors may have different residue
characteristics.
-/
namespace ACSP.Hermitian
open Filter Topology

def LocalNorm (A : Type*) [Ring A] [StarRing A] [TopologicalSpace A] : Prop :=
  ∀ W ∈ 𝓝 (1:A), ∀ᶠ a in 𝓝 (1:A), star a = a → ∃ b ∈ W, b * a * star b = 1

theorem local_self_adjoint (P : Type*) [NontriviallyNormedField P] [CharZero P]
    (A : Type*) [NormedRing A] [NormedAlgebra P A] [CompleteSpace A]
    [StarRing A] [ContinuousStar A] :
    ∀ W ∈ 𝓝 (1:A), ∀ᶠ a in 𝓝 (1:A), star a = a →
      ∃ b ∈ W, IsUnit b ∧ star b = b ∧ b * a * star b = 1 := by
  intro W hW
  have hm : 0 < (2:ℕ) := by decide
  have closed := LocalPower.equalizer P (f := star) (g := id) hm
    continuous_star.continuousAt continuousAt_id (star_one A) rfl (fun x : A => star_pow x 2)
    (fun _ => rfl)
  have inv : Tendsto (Ring.inverse : A → A) (𝓝 1) (𝓝 1) := by
    simpa using (NormedRing.inverse_continuousAt (1:Aˣ)).tendsto
  have near : {y : A | IsUnit y} ∩ Ring.inverse ⁻¹' W ∈ 𝓝 1 :=
    inter_mem (Units.nhds (1:Aˣ)) (inv hW)
  filter_upwards [LocalPower.roots P (P := fun a => star a = a) hm closed near] with a ha self
  obtain ⟨y,⟨unit,mem⟩,hy,rfl⟩ := ha self
  change star y = y at hy
  have left := Ring.inverse_mul_cancel y unit
  have right := congrArg star left
  rw [star_mul,hy,star_one] at right
  have selfInv : star (Ring.inverse y) = Ring.inverse y :=
    unit.mul_right_inj.mp (right.trans (Ring.mul_inverse_cancel y unit).symm)
  exact ⟨Ring.inverse y,mem,isUnit_iff_exists.mpr ⟨y,left,Ring.mul_inverse_cancel y unit⟩,
    selfInv,by rw [pow_two,← mul_assoc,left,one_mul,right]⟩

theorem local_norm (P : Type*) [NontriviallyNormedField P] [CharZero P]
    (A : Type*) [NormedRing A] [NormedAlgebra P A] [CompleteSpace A]
    [StarRing A] [ContinuousStar A] : LocalNorm A := by
  intro W hW
  filter_upwards [local_self_adjoint P A W hW] with a ha self
  obtain ⟨b,hb,_,_,eq⟩ := ha self
  exact ⟨b,hb,eq⟩

theorem local_product {I : Type*} [Finite I] {A : I → Type*}
    [∀ i, Ring (A i)] [∀ i, StarRing (A i)] [∀ i, TopologicalSpace (A i)]
    (loc : ∀ i, LocalNorm (A i)) : LocalNorm (∀ i, A i) := by
  intro W hW
  rw [nhds_pi,mem_pi] at hW
  obtain ⟨S,_,U,hU,sub⟩ := hW
  rw [nhds_pi]
  filter_upwards [eventually_pi (fun i => loc i (U i) (hU i))] with a lift self
  choose b hb good using fun i => lift i (congrFun self i)
  exact ⟨b,sub (fun i _ => hb i),funext good⟩

end ACSP.Hermitian
