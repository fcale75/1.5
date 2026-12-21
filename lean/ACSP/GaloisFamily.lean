import ACSP.TraceQuotient
import ACSP.HeckeCoefficients
import Mathlib.Data.ZMod.Basic

/-!
# Galois input for the definite quaternion class set

The global inputs are continuous integral representations and Chebotarev
density, with a quadratic character ramified at the split place. At the
division place only the odd orders of the finite wild inertia quotients
are used here. The local depth implication is separate.
-/
namespace ACSP.Hecke
open Matrix OddDivision
noncomputable section

abbrev C2 := Multiplicative (ZMod 2)

def bit (x : C2) : Bool := decide (x.toAdd ≠ 0)

theorem bit_mul : ∀ x y : C2, bit (x*y) = (bit x ^^ bit y) := by decide

structure GaloisFamily (K I Q : Type) [NormedField K] [IsUltrametricDist K] where
  decay : ‖(2:K)‖ < 1
  Γ : Type
  [group : Group Γ]
  [top : TopologicalSpace Γ]
  [tg : IsTopologicalGroup Γ]
  [compact : CompactSpace Γ]
  [td : TotallyDisconnectedSpace Γ]
  frob : Q → Γ
  density : Dense {x | ∃ q, IsConj x (frob q)}
  ρ : I → Γ →* GL (Fin 2) (order K)
  cont : ∀ i a b, Continuous (fun g => (ρ i g).val a b)
  ε : Γ →* C2
  lc : IsLocallyConstant ε
  atP : Subgroup Γ
  unram : ∀ i, atP ≤ (ρ i).ker
  ramified : ∃ g ∈ atP, bit (ε g) = true
  wild : Subgroup Γ
  [cp : CompactSpace wild]
  odd : ∀ N : OpenNormalSubgroup wild, Odd N.toOpenSubgroup.toSubgroup.index

attribute [instance] GaloisFamily.group GaloisFamily.top GaloisFamily.tg
  GaloisFamily.compact GaloisFamily.td GaloisFamily.cp

namespace GaloisFamily
variable {K Q I k : Type} [NormedField K] [IsUltrametricDist K] (P : GaloisFamily K I Q)

def eig (i : I) (q : Q) : order K := (P.ρ i (P.frob q)).val.trace
def sign (q : Q) : Bool := bit (P.ε (P.frob q))
def inertia (i : I) : P.wild →* GL (Fin 2) (order K) := (P.ρ i).comp P.wild.subtype

variable [CharZero K]

theorem order_odd (i : I) (w : P.wild) : ∃ m : ℕ, Odd m ∧ P.inertia i w ^ m = 1 :=
  Inertia.odd_order (fun n => open_multiples (pow_ne_zero n two_ne_zero)) (separated P.decay)
    (Inertia.odd_powers_of_index P.odd) _ (fun a b => (P.cont i a b).comp continuous_subtype_val) w

variable [Finite I] [Field k] [CharP k 2] (σ : order K →+* k)

def modulus (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) : Ideal (order K) :=
  Ideal.span {(2:order K)^n}

theorem open_kernel (n : ℕ) : IsOpen ((reduction P.ρ (modulus K n)).ker : Set P.Γ) := by
  apply reduction_open _ _ P.cont
  have eq : (modulus K n : Set (order K)) = {x | (2:order K)^n ∣ x} :=
    Set.ext fun _ => Ideal.mem_span_singleton
  rw [eq]
  exact open_multiples (pow_ne_zero n two_ne_zero)

theorem hit_all (w : P.wild) :
    ∃ q, ∀ i, σ (P.eig i q) = σ (P.inertia i w).val.trace := by
  obtain ⟨q,hq⟩ := frobenius_classes P.frob P.density _ (P.open_kernel 1)
    (QuotientGroup.mk' _ w.val)
  refine ⟨q,fun i => ?_⟩
  have dv := Ideal.mem_span_singleton.mp (trace_conj P.ρ (modulus K 1) hq i)
  obtain ⟨a,ha⟩ := dv
  apply sub_eq_zero.mp
  change σ (P.ρ i (P.frob q)).val.trace - σ (P.ρ i w.val).val.trace = 0
  rw [← map_sub,ha,pow_one,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul]

theorem hit (i : I) (w : P.wild) :
    ∃ q, σ (P.eig i q) = σ (P.inertia i w).val.trace := by
  obtain ⟨q,h⟩ := P.hit_all σ w
  exact ⟨q,h i⟩

end GaloisFamily
end
end ACSP.Hecke
