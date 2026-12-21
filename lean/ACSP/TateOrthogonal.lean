import ACSP.OneTateSign
import ACSP.ThetaOneSign

/-!
# The pairing between distinct odd places is trivial

Approximate the sign change at one place by a rational isometry
with denominator one. Pullback inverts one point and fixes the
other. Nonvanishing of the initial space detects the scalar.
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

variable {X : Type} [AddCommGroup X]
variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {A : Inversion.Action E (B.hermitian d).group} {S : Choices B d} {i : I}

attribute [local instance] OddPlace.prime_fact
variable [CharP k 2] [IsAlgClosed k]


variable {T : TateLevels F I k Z X}
omit [CharZero D] [CharP k 2] [IsAlgClosed k] in
theorem TateLevels.Isogeny.same {g : (L).H} {f : Z →ₗ[k] Z}
    (H : T.Isogeny S g 1 f) (j : OddIndex) :
    ∃ P : (T.level j).Pull (T.level j) f,
      ∀ x y, H.h ((T.torsion j).label y) = (T.torsion j).label x →
        P.graph.Over x.toMul y.toMul := by
  have at_index (r : OddIndex) (eq : 1*j = r) :
      ∃ P : (T.level j).Pull (T.level r) f,
      ∀ x y, H.h ((T.torsion r).label y) = (T.torsion j).label x →
        P.graph.Over x.toMul y.toMul := by
    subst r
    exact ⟨H.pull j,H.over j⟩
  exact at_index j (one_mul j)

namespace TateData
variable (D₀ : TateData T A S i) (dense : DenseRange (FiniteIsometries.diagonal B d)) {J : Type} [Nonempty J]
    (b : Basis J k (T.level 1).space)

set_option maxHeartbeats 670000 in
include D₀ dense b in
theorem orthogonal (j : OddIndex) (w v : OddPlace F) (ne : w ≠ v)
    (x y : Additive (T.level j).K) (m : Vec I (FieldAt w)) (n : Vec I (FieldAt v))
    (hx : (T.torsion j).label x = T.q w m) (hy : (T.torsion j).label y = T.q v n) :
    (T.level j).Pairing x.toMul y.toMul 1 := by
  obtain ⟨g,hg,hm,hn⟩ := S.sign_rational w v T dense ne m n
  have two : g⁻¹ ∈ A.Δ := by
    apply D₀.domain
    intro t ht
    have e : ((ρ) g⁻¹) t ∈ S.localLevel t := (show (ρ) g⁻¹ ∈ S.box.level by
      rw [map_inv]; exact S.box.level.inv_mem hg) t
    rwa [S.at_two ht] at e
  let r : A.Δ := ⟨g⁻¹,two⟩
  have den : S.Clears ((ρ) r.val)⁻¹ 1 := by
    change S.Clears ((ρ) g⁻¹)⁻¹ 1
    rw [map_inv,inv_inv]
    exact S.integral_clears hg
  obtain ⟨P⟩ := D₀.pullback r 1 den
  obtain ⟨U,o⟩ := P.same j
  have act (s : OddPlace F) (a : Vec I (FieldAt s)) :
      P.h (T.q s a) = T.q s (Sp.act ((S.place s).factor.proj ((ρ) g)) a) := by
    rw [P.tate]
    simp [r]
  apply U.one_sign
  · let a := b (Classical.arbitrary J)
    have incl : (T.level 1).space ≤ (T.level j).space :=
      T.tower.incl (show (1 : OddIndex) ≤ j from ⟨j,(mul_one j).symm⟩)
    exact ⟨⟨a.val,incl a.property⟩,fun h => b.ne_zero _ (Subtype.ext
      ((A.classes r).injective (h.trans (map_zero _).symm)))⟩
  · apply Additive.ofMul.injective
    apply (T.torsion j).inj
    change (T.torsion j).label (x+y) = (T.torsion j).label (y+x)
    rw [map_add,map_add,add_comm]
  · apply o x (-x)
    rw [map_neg,map_neg,hx,act,hm,neg_neg]
  · apply o y y
    rw [hy,act,hn]

def action (D₀ : TateData T A S i) (dense : DenseRange ρ)
    (b : Basis J k (T.level 1).space) : TateAction T A S i where
  toTateData := D₀
  orthogonal := D₀.orthogonal dense b

end TateData
end HamiltonSplit
end
end ACSP.Arithmetic
