import ACSP.HamiltonFinitePairing
import ACSP.OddEvaluation

/-! # Admissible pullbacks in the Hamilton case -/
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

variable {X : Type} [AddCommGroup X]
variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

local notation "Λ" => fun v : OddPlace F => Sp.Parameter.lattice (I := I) (ringAt v)
open scoped Classical

namespace Choices
variable (S : Choices B d)

omit [CharZero D] in
theorem clear_mul {g h : (L).H} {a b : OddIndex} (x : S.Clears g a) (y : S.Clears h b) :
    S.Clears (g*h) (a*b) := by
  intro v r s
  rw [map_mul]
  let U := ((S.place v).factor.proj g).val
  let V := ((S.place v).factor.proj h).val
  change (a.n*b.n) • (U*V) r s ∈ ringAt v
  rw [mul_smul,Matrix.mul_apply,Finset.smul_sum,Finset.smul_sum]
  apply (ringAt v).sum_mem
  intro t _
  rw [← mul_smul_comm,← smul_mul_assoc]
  exact (ringAt v).mul_mem (x v r t) (y v t s)

omit [CharZero D] in
theorem clear_one (a : OddIndex) : S.Clears 1 a := by
  intro v b c
  rw [map_one]
  apply (ringAt v).nsmul_mem
  change (1 : Matrix (I ⊕ I) (I ⊕ I) (FieldAt v)) b c ∈ ringAt v
  rw [Matrix.one_apply]
  split <;> simp

def denominators (Δ : Subgroup (B.hermitian d).group) : Denominators Δ where
  valid g a := S.Clears ((ρ) g.val)⁻¹ a
  exists_valid g := (S.clear ((ρ) g.val)⁻¹).exists
  one a := by rw [Subgroup.coe_one,map_one,inv_one]; exact S.clear_one a
  mul {g h a b} x y := by
    rw [Subgroup.coe_mul,map_mul,_root_.mul_inv_rev,mul_comm a b]
    exact S.clear_mul y x

end Choices

namespace TateLevels
variable (T : TateLevels F I k Z X) (S : Choices B d)
    (E : Evaluation k N Z) (Δ : Subgroup (B.hermitian d).group)

abbrev EvaluationPulls := OddEvaluation E (fun j => (T.level j).space) Δ (S.denominators Δ)

variable {T S E Δ}

structure Pullback (T : TateLevels F I k Z X) (S : Choices B d)
    (P : T.EvaluationPulls S E Δ) (g : Δ) (a : OddIndex)
    (ha : (S.denominators Δ).valid g a) where
  h : X →+ X
  tate : ∀ v m, h (T.q v m) = T.q v
    (a.n • Sp.act ((S.place v).factor.proj ((ρ) g.val))⁻¹ m)
  graph : ∀ j, ThetaExtension.Symmetry.Pullback (T.level j).S (T.level (a*j)).S
  over : ∀ j x y, h ((T.torsion (a*j)).label y) = (T.torsion j).label x →
    (graph j).Over x.toMul y.toMul
  compatible : ∀ j u w, (u,w) ∈ (graph j).graph → ∀ z : (T.level j).space,
    P.onLevel ha j ((T.level j).ρ u z) = (T.level (a*j)).ρ w (P.onLevel ha j z)

variable {P : T.EvaluationPulls S E Δ} {g : Δ} {a : OddIndex}
    {ha : (S.denominators Δ).valid g a}

def Pullback.isogeny (H : T.Pullback S P g a ha) :
    T.Isogeny S ((ρ) g.val) a (P.action.classes g).toLinearMap where
  h := H.h
  tate := H.tate
  over := H.over
  pull j := by
    have maps (x : Z) (hx : x ∈ (T.level j).space) :
        P.action.classes g x ∈ (T.level (a*j)).space := by
      exact (P.classes_eq ha j ⟨x,hx⟩).symm ▸ (P.onLevel ha j ⟨x,hx⟩).property
    refine ⟨H.graph j,maps,?_⟩
    intro u w e z
    refine (P.classes_eq ha j ((T.level j).ρ u z)).trans ?_
    refine (congrArg Subtype.val (H.compatible j u w e z)).trans ?_
    exact congrArg (fun t => ((T.level (a*j)).ρ w t).val)
      (Subtype.ext (P.classes_eq ha j z).symm)

variable [CharP k 2] [IsAlgClosed k]

def tateAction (P : T.EvaluationPulls S E Δ) (pair : FinitePairing T S)
    (point : B.pointAt d i ∈ Δ)
    (domain : ∀ g, (∀ w : Pl, ∀ h : (2 : 𝓞 F) ∈ w.asIdeal, (ρ) g w ∈ S.two w h) → g ∈ Δ)
    (geo : ∀ g a ha, Nonempty (T.Pullback S P g a ha)) :
    TateData T P.action S i where
  toFinitePairing := pair
  point := point
  domain := domain
  pullback g a ha := (geo g a ha).map Pullback.isogeny

end TateLevels
end HamiltonSplit
end
end ACSP.Arithmetic

