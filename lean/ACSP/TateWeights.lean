import ACSP.HamiltonFinitePairing
import ACSP.ThetaMultiplicity

/-! # Distinct Tate coordinates give distinct weights under integral translations -/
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

namespace Operators

variable (H : Operators A S i)

def integralOp (l : Σ v, (Λ) v) : Module.End k Z := (H.u l.1 l.2.val).toLinearMap

theorem integral_commute (l t : Σ v, (Λ) v) : Commute (H.integralOp l) (H.integralOp t) := by
  obtain ⟨v,m⟩ := l
  obtain ⟨w,n⟩ := t
  apply LinearMap.ext
  intro z
  change H.u v m (H.u w n z) = H.u w n (H.u v m z)
  by_cases h : v = w
  · subst w
    have e := weight_eq (ψ := H.ψ v) n.val m
    rw [(H.conductor v).integral _ (integral_form v _ _ n.property m.property),Units.val_one,
      Theta.weight, div_eq_one_iff_eq (Units.ne_zero _)] at e
    rw [(H.law v).mul,(H.law v).mul,add_comm m.val n.val,e]
  exact H.commute w v h n m z

def weights (s : Finset (OddPlace F)) (r : ∀ v : OddPlace F, Vec I (FieldAt v))
    (l : Σ v, (Λ) v) : k :=
  if l.1 ∈ s then Theta.weight (phase (H.ψ l.1)) ((Λ) l.1) (r l.1) l.2 else 1

theorem separate (T : TateLevels F I k Z X) (s : Finset (OddPlace F))
    {r t : ∀ v : OddPlace F, Vec I (FieldAt v)}
    (h : H.weights s r = H.weights s t) :
    ∑ v ∈ s, T.q v (r v) = ∑ v ∈ s, T.q v (t v) := by
  refine Finset.sum_congr rfl fun v hv => ?_
  have diff : r v - t v ∈ (Λ) v := by
    apply (H.conductor v).separates
    funext l
    simpa only [weights,hv,↓reduceIte] using congrFun h ⟨v,l⟩
  exact sub_eq_zero.mp ((map_sub (T.q v) _ _).symm.trans (T.van _ _ diff))

theorem translates (s : Finset (OddPlace F)) (r : ∀ v : OddPlace F, Vec I (FieldAt v))
    (V : Submodule k Z) (stable : ∀ v z, z ∈ V → H.u v (r v) z ∈ V) :
    ∃ b : Z ≃ₗ[k] Z, (∀ z ∈ V, b z ∈ V) ∧
      ∀ z ∈ H.initial, ∀ l, H.integralOp l (b z) = H.weights s r l • b z := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearEquiv.refl _ _,fun _ h => h,?_⟩
    rintro z hz ⟨v,m⟩
    simpa [weights,integralOp] using hz v m m.property
  | @insert v s hv ih =>
    obtain ⟨b,mapb,eig⟩ := ih
    refine ⟨b.trans (H.u v (r v)),fun z hz => stable v _ (mapb z hz),?_⟩
    rintro z hz ⟨w,n⟩
    change H.u w n (H.u v (r v) (b z)) = _ • H.u v (r v) (b z)
    have e := eig z hz ⟨w,n⟩
    change H.u w n (b z) = _ • b z at e
    by_cases h : w = v
    · subst w
      have fixed : Theta.Fixed ((Λ) v) (H.u v) (b z) := by
        intro m hm
        have f := eig z hz ⟨v,⟨m,hm⟩⟩
        simpa [integralOp,weights,hv] using f
      rw [Theta.eigen (H.law v) fixed (r v) n]
      simp [weights]
    rw [H.commute v w h, e, map_smul]
    simp [weights,h]

end Operators
end HamiltonSplit
end
end ACSP.Arithmetic

