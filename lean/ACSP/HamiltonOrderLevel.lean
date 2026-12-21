import ACSP.HamiltonTwoCongruence
import ACSP.OrderAboveTwo
import ACSP.TraceIdele

/-! # One choice of the Hamilton level above two -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)

variable {W : Type} [Ring W]
open Inversion

def SmallLevel (S : Choices B d) (ρ : G →* W) (O : Subring W) (c : ℕ) : Prop :=
  ∀ g : G, (∀ v h, (δ) g v ∈ S.two v h) →
    ∃ u ∈ aboveTwo O, (2^c : ℕ) • u = ρ g - 1

theorem exists_small_level (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
    (O : Subring (Mat)) (full : Submodule.span ℚ (O : Set (Mat)) = ⊤) (c : ℕ) :
    ∃ S : Choices B d, S.scale = OddPlace.idele F ∧ SmallLevel S (Hamilton.action b ha hb d) O c := by
  obtain ⟨K,cp,h⟩ := two_congruence B b d ha hb O.toAddSubgroup full c
  exact ⟨choices ha hb (OddPlace.idele F) K cp,rfl,h⟩

variable {S : Choices B d} {ρ : (B.hermitian d).group →* W} {O : Subring W} {c : ℕ}

theorem SmallLevel.member (h : SmallLevel S ρ O c) (g : G)
    (ok : ∀ v t, (δ) g v ∈ S.two v t) : ρ g ∈ aboveTwo O := by
  obtain ⟨u,hu,e⟩ := h g ok
  exact (sub_add_cancel (ρ g) 1) ▸ (show ρ g - 1 + 1 ∈ aboveTwo O by
    rw [← e]
    exact (aboveTwo O).add_mem ((aboveTwo O).toAddSubgroup.nsmul_mem hu _) (aboveTwo O).one_mem)

theorem SmallLevel.contains (h : SmallLevel S ρ O c) (g : G)
    (ok : ∀ v t, (δ) g v ∈ S.two v t) : g ∈ domain O ρ := by
  refine ⟨h.member g ok,h.member g⁻¹ ?_⟩
  intro v t
  rw [map_inv]
  exact (S.two v t).inv_mem (ok v t)

theorem Choices.box_two (g : G) (h : (δ) g ∈ S.box.level) :
    ∀ v t, (δ) g v ∈ S.two v t := by
  intro v t
  rw [← S.at_two t]
  exact h v

theorem Choices.box_clears (g : G) (h : (δ) g ∈ S.box.level) : S.Clears ((δ) g) 1 := by
  intro v i j
  rw [OddIndex.n_one,one_smul]
  have a : (δ) g v.val ∈ S.localLevel v.val := h v.val
  rw [S.at_odd] at a
  exact a i j

end
end ACSP.Arithmetic.HamiltonSplit
