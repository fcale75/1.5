import ACSP.HamiltonFinitePairing

/-!
# Changing the sign of one torsion point

At one odd place choose minus the identity, at the others the
identity. Approximate this adelic element inside the integral level.
The actions on any two given torsion points are locally constant.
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
local notation "ρ" => FiniteIsometries.diagonal B d

variable {X : Type} [AddCommGroup X]
variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

attribute [local instance] OddPlace.prime_fact
variable [CharP k 2] [IsAlgClosed k]

namespace Choices
variable (S : Choices B d) (w v : OddPlace F)

def minus (P I : Type) [Field P] [DecidableEq I] [Fintype I] : GroupSp I P :=
  ⟨-1,by change ((-1 : Matrix (I ⊕ I) (I ⊕ I) P) * J I P * (-1)ᵀ) = J I P; simp⟩

theorem sign_integral : (S.place w).factor.incl (minus (FieldAt w) I) ∈ S.box.level := by
  intro t
  let a := minus (FieldAt w) I
  let b : (L).G w.val := (S.place w).chart a
  change ((L).factor t).proj (((L).factor w.val).incl b) ∈ S.localLevel t
  by_cases ht : t = w.val
  · subst t
    rw [((L).factor w.val).left,S.at_odd]
    change (S.place w).chart.symm ((S.place w).chart a) ∈ matrices (ringAt w) I
    rw [ContinuousMulEquiv.symm_apply_apply]
    intro i j
    change (-1 : Matrix (I ⊕ I) (I ⊕ I) (FieldAt w)) i j ∈ ringAt w
    rw [Matrix.neg_apply,one_apply]
    split <;> simp
  rw [(L).disjoint ht]
  exact (S.localLevel t).one_mem

theorem integral_clears {g : (L).H} (hg : g ∈ S.box.level) : S.Clears g 1 := by
  intro t i j
  have ht : g t.val ∈ S.localLevel t.val := hg t.val
  rw [S.at_odd] at ht
  exact (ringAt t).nsmul_mem (show ((S.place t).factor.proj g).val i j ∈ ringAt t from ht i j) _

variable (T : TateLevels F I k Z X)

omit [CharP k 2] [IsAlgClosed k] in
theorem near_torsion (m : Vec I (FieldAt v)) (g : (L).H) :
    ∀ᶠ a in 𝓝 g, T.q v (Sp.act ((S.place v).factor.proj a) m) =
      T.q v (Sp.act ((S.place v).factor.proj g) m) := by
  let f (a : (L).H) := Sp.act ((S.place v).factor.proj a) m
  have ct : Continuous f := (continuous_subtype_val.matrix_mulVec continuous_const).comp (S.place v).pr
  have op : IsOpen (ringAt v : Set (FieldAt v)) := Valued.isOpen_integer _
  have near (i) : ∀ᶠ a in 𝓝 g, (f a - f g) i ∈ ringAt v :=
    ((continuous_apply i).comp (ct.sub continuous_const)).continuousAt
      (op.mem_nhds (by simp [f]))
  filter_upwards [eventually_all.mpr near] with a ha
  exact sub_eq_zero.mp ((map_sub (T.q v) (f a) (f g)).symm.trans (T.van v _ ha))

omit [CharP k 2] [IsAlgClosed k] in
theorem sign_rational (dense : DenseRange ρ) (ne : w ≠ v)
    (m : Vec I (FieldAt w)) (n : Vec I (FieldAt v)) :
    ∃ g : (B.hermitian d).group, (ρ) g ∈ S.box.level ∧
      T.q w (Sp.act ((S.place w).factor.proj ((ρ) g)) m) = - T.q w m ∧
      T.q v (Sp.act ((S.place v).factor.proj ((ρ) g)) n) = T.q v n := by
  let t := (S.place w).factor.incl (minus (FieldAt w) I)
  have nb : ∀ᶠ a in 𝓝 t, a ∈ S.box.level :=
    S.box.level.isOpen.eventually_mem (S.sign_integral w)
  obtain ⟨_,⟨ha,hm,hn⟩,g,rfl⟩ := mem_closure_iff_nhds.mp (dense t) _
    (nb.and ((S.near_torsion w T m t).and (S.near_torsion v T n t)))
  refine ⟨g,ha,?_,?_⟩
  · rw [hm]
    unfold t
    rw [(S.place w).factor.left]
    change T.q w ((-1 : Matrix _ _ _) *ᵥ m) = _
    rw [neg_mulVec,one_mulVec,map_neg]
  rw [hn]
  unfold t
  have neq : (S.place v).v ≠ (S.place w).v := fun e => ne (Subtype.ext e.symm)
  rw [(S.place v).disjoint (S.place w) neq,Sp.act_one]

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
