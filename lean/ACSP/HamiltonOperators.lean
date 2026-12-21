import ACSP.HamiltonPrime

/-!
# One system of translations for all odd places

At a fixed prime v use the coherent classes invariant under the
integral translations at the other primes. The local rational group
preserves this subspace by covariance. Its subgroup at full integral
level acts trivially on the classes fixed at v as well.
-/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d

open Inversion Kernel
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous
variable [CharZero D]
local notation "ρ" => FiniteIsometries.diagonal B d

namespace Choices
variable (S : Choices B d) (i : I) (v : OddPlace F)

theorem away_at (g : (L).H) {w : Pl} (ne : w ≠ v.val) :
    (S.theta i v).away g w = g w := by
  let x := ((S.product i).π v) g
  have e : (S.place v).factor.incl x w = 1 := (L).disjoint ne _
  change ((S.place v).factor.incl x w)⁻¹ * g w = _
  rw [e,inv_one,one_mul]

theorem at_other {g : (B.hermitian d).group} (h : g ∈ (S.theta i v).group) {w : Pl} (ne : w ≠ v.val) :
    (ρ) g w ∈ S.localLevel w := by
  rw [← S.away_at i v _ ne]
  exact h.1 w

theorem at_other_odd {g : (B.hermitian d).group} (h : g ∈ (S.theta i v).group) {w : OddPlace F} (ne : w ≠ v) :
    ∀ a b, ((S.place w).factor.proj ((ρ) g)).val a b ∈ ringAt w := by
  have e := S.at_other i v h (show w.val ≠ v.val from mt Subtype.ext ne)
  rw [S.at_odd] at e
  exact e

end Choices

variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

structure Operators (A : Inversion.Action E (B.hermitian d).group) (S : Choices B d) (i : I) where
  point : B.pointAt d i ∈ A.Δ
  domain : ∀ g, (∀ w : Pl, ∀ h : (2 : 𝓞 F) ∈ w.asIdeal,
    (ρ) g w ∈ S.two w h) → g ∈ A.Δ
  ψ : ∀ v : OddPlace F, Multiplicative (FieldAt v) →* kˣ
  conductor : ∀ v, SelfDual (ringAt v) (ψ v)
  u : ∀ v : OddPlace F, Vec I (FieldAt v) → Z ≃ₗ[k] Z
  law : ∀ v, Theta.Law (phase (ψ v)) (u v)
  commute : ∀ v w, w ≠ v → ∀ m n z, u w n (u v m z) = u v m (u w n z)
  cov : ∀ v (g : A.Δ) m z, A.classes g (u v m z) =
    u v (act ((S.place v).factor.proj ((ρ) g.val)) m) (A.classes g z)

namespace Operators
variable (H : Operators A S i)

def initial : Submodule k Z where
  carrier := {z | ∀ v, Theta.Fixed (Sp.Parameter.lattice (ringAt v)) (H.u v) z}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy v a ha := by rw [map_add,hx v a ha,hy v a ha]
  smul_mem' c _ hx v a ha := by rw [map_smul,hx v a ha]

def away (v : OddPlace F) : Submodule k Z where
  carrier := {z | ∀ w, w ≠ v → Theta.Fixed (Sp.Parameter.lattice (ringAt w)) (H.u w) z}
  zero_mem' _ _ _ _ := map_zero _
  add_mem' hx hy w ne a ha := by rw [map_add,hx w ne a ha,hy w ne a ha]
  smul_mem' c _ hx w ne a ha := by rw [map_smul,hx w ne a ha]

def pointAt : A.Δ := ⟨B.pointAt d i,H.point⟩

def lifts (triv : ∀ g : A.Δ, (ρ) g.val ∈ S.box.level →
    ∀ z ∈ H.initial, A.classes g z = z) (v : OddPlace F) :
    Theta.Lifts A H.pointAt (S.theta i v) (ringAt v) (H.u v) where
  le := by
    intro g h
    apply H.domain
    intro w hw
    have e := S.at_other i v h (show w ≠ v.val from by rintro rfl; exact v.property hw)
    rwa [S.at_two hw] at e
  cov := H.cov v
  E := H.away v
  translate m z hz w ne n hn := by
    rw [H.commute v w ne,hz w ne n hn]
  stable g hg z hz w ne n hn := by
    let a := (S.place w).factor.proj ((ρ) g.val)
    have mem := lattice_inv (S.at_other_odd i v hg ne) n hn
    have e := H.cov w g (act a⁻¹ n) z
    change A.classes g (H.u w (act a⁻¹ n) z) =
      H.u w (act a (act a⁻¹ n)) (A.classes g z) at e
    rw [← act_mul,mul_inv_cancel,act_one,hz w ne _ mem] at e
    exact e.symm
  initial g hg z hz fixed := by
    apply triv g hg.1
    intro w
    by_cases ne : w = v
    · subst w; exact fixed
    exact hz w ne

end Operators
end HamiltonSplit
end
end ACSP.Arithmetic
