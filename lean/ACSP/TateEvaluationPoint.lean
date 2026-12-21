import ACSP.CurveFirstFactor
import ACSP.SheafSectionProducts

/-! # The two translation points at a prime level

A vector with first coordinate ±1/p has theta label ±1/p² at level p.
This label lies on the first abelian subvariety. Multiplication by p gives
the point used to evaluate an ordinary section.
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain Sp Inversion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F I : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I]
    {k Z X B : Type} [Field k] [AddCommGroup Z] [Module k Z] [AddCommGroup X] [AddCommGroup B]
    {v : OddPlace F}

def OddPlace.index (v : OddPlace F) : OddIndex := ⟨v.p,v.odd⟩

theorem OddPlace.opposites.integral (t : v.opposites) : v.p • t.val ∈ ringAt v := by
    have a : v.p • v.fraction = 1 := by
      rw [fraction,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr v.prime.ne_zero)]
    rcases t.property with eq|eq
    · rw [eq,a]; exact (ringAt v).one_mem
    rw [eq,smul_neg,a]; exact (ringAt v).neg_mem (ringAt v).one_mem

omit [Fintype I] in
theorem OddPlace.opposites.domain (t : v.opposites) (i : I) :
    ReflectionRoot.shift i t.val ∈ v.index.domain (ringAt v) := by
  change v.p • shiftLine i v t.val ∈ Sp.Parameter.lattice (ringAt v)
  rw [← map_nsmul]
  intro a
  change ReflectionRoot.shift i _ a ∈ ringAt v
  rcases a with a|a
  · exact (ringAt v).zero_mem
  by_cases e : a = i
  · subst a; simpa [ReflectionRoot.shift] using t.integral
  simp [ReflectionRoot.shift,e]

variable (T : TateLevels F I k Z X) (i : I) (inc : B →+ X)
    (a : FieldAt v →+ B) (ker : ∀ x, a x = 0 ↔ x ∈ ringAt v)
    (line : ∀ x, inc (a x) = T.q v (ReflectionRoot.shift i x))

def OddPlace.opposites.lift (t : v.opposites) (a : FieldAt v →+ B) : B :=
  a (v.fraction * t.val)

theorem OddPlace.opposites.multiple (t : v.opposites) :
    v.p • t.lift a = a t.val := by
  rw [lift,← map_nsmul]
  apply congrArg a
  change v.p • ((v.p : FieldAt v)⁻¹ * t.val) = t.val
  rw [nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr v.prime.ne_zero)]

include ker in
theorem OddPlace.opposites.order (t : v.opposites) : addOrderOf (t.lift a) = v.p ^ 2 := by
  have : Fact v.p.Prime := ⟨v.prime⟩
  apply addOrderOf_eq_prime_pow (p := v.p) (n := 1)
  · rw [pow_one,t.multiple,ker]
    rcases t.property with h|h
    · rw [h]; exact v.nonintegral
    rw [h]; exact fun z => v.nonintegral (by simpa using (ringAt v).neg_mem z)
  · rw [show 1+1 = 2 from rfl,sq,mul_smul,t.multiple,← map_nsmul,ker]
    exact t.integral

omit [Fintype I] in
include line in
theorem OddPlace.opposites.label (t : v.opposites) :
    (T.torsion v.index).label (T.point v.index v ⟨_,t.domain i⟩) = inc (t.lift a) := by
  rw [TateLevels.point,OddTorsion.label_point,lift,line]
  apply congrArg (T.q v)
  change v.fraction • ReflectionRoot.shift i t.val = ReflectionRoot.shift i _
  funext j
  rcases j with j|j
  · simp [ReflectionRoot.shift]
  by_cases e : j = i <;> simp [ReflectionRoot.shift,e]

variable [CharP k 2] [IsAlgClosed k]

include line in
/-- The scalar comparing the geometric theta lift to the symmetric
lift is independent of the cohomology class. -/
theorem OddPlace.opposites.translation (t : v.opposites) (g : (T.level v.index).T)
    (hg : (T.torsion v.index).label (.ofMul ((T.level v.index).E.q g)) = inc (t.lift a)) :
    ∃ c : kˣ, ∀ z : (T.level v.index).space,
      T.tower.translation v (ReflectionRoot.shift i t.val) z.val =
        c.val • ((T.level v.index).ρ g z).val := by
  let D := T.level v.index
  let x := (T.point v.index v ⟨_,t.domain i⟩).toMul
  have hx : D.E.q (D.S.lift x) = D.E.q g := by
    rw [D.S.projects]
    apply Additive.ofMul.injective
    apply (T.torsion v.index).inj
    exact (t.label T i inc a line).trans hg.symm
  obtain ⟨c,eq⟩ := D.E.compare hx
  refine ⟨c,fun z => ?_⟩
  rw [T.tower.translation_eq (j := v.index) _ (t.domain i) z]
  change (D.ρ (D.S.lift x) z).val = _
  rw [eq,map_mul,LinearEquiv.mul_apply,D.scalar]
  rfl

end
end ACSP.Arithmetic.HamiltonSplit
