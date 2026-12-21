import ACSP.HamiltonPrime
import ACSP.OddDenominators

/-! # Clearing denominators at every odd place with one odd integer -/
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

open Inversion

namespace OddPlace
variable (v : OddPlace F)

theorem clear_scalar (x : FieldAt v) :
    ∀ᶠ j : OddIndex in atTop, j.n • x ∈ ringAt v := by
  have lim : Tendsto (fun n : ℕ => (v.p : FieldAt v)^n * x) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one v.decay).mul_const x
  have op : IsOpen (ringAt v : Set (FieldAt v)) := Valued.isOpen_integer _
  obtain ⟨n,hn⟩ := (lim.eventually (op.mem_nhds (ringAt v).zero_mem)).exists
  let r : OddIndex := ⟨v.p^n,v.odd.pow⟩
  have m : r.n • x ∈ ringAt v := by
    change (v.p^n : ℕ) • x ∈ _
    rw [nsmul_eq_mul,Nat.cast_pow]
    exact hn
  filter_upwards [eventually_ge_atTop r] with j h
  obtain ⟨a,rfl⟩ := h
  rw [OddIndex.n_mul,mul_smul]
  exact (ringAt v).nsmul_mem m _

omit [DecidableEq I] in
theorem exhaust (x : Vec I (FieldAt v)) : ∃ j : OddIndex, x ∈ j.domain (ringAt v) := by
  have h : ∀ᶠ j : OddIndex in atTop, ∀ i, j.n • x i ∈ ringAt v :=
    eventually_all.mpr (fun i => v.clear_scalar (x i))
  obtain ⟨j,hj⟩ := h.exists
  exact ⟨j,hj⟩

end OddPlace

namespace Choices
variable (S : Choices B d)

def Clears (g : (L).H) (a : OddIndex) : Prop :=
  ∀ (v : OddPlace F) b c, a.n • ((S.place v).factor.proj g).val b c ∈ ringAt v

theorem clear (g : (L).H) : ∀ᶠ a in atTop, S.Clears g a := by
  have integral : ∀ᶠ v : Pl in cofinite, g v ∈ S.localLevel v := by
    filter_upwards [S.equal,g.eventually] with v e h
    rw [e]
    exact h
  have fin : {v : OddPlace F | g v.val ∉ S.localLevel v.val}.Finite :=
    (eventually_cofinite.mp integral).preimage Subtype.val_injective.injOn
  have h : ∀ᶠ a : OddIndex in atTop,
      ∀ v ∈ {v : OddPlace F | g v.val ∉ S.localLevel v.val},
      ∀ b c, a.n • ((S.place v).factor.proj g).val b c ∈ ringAt v := by
    apply (eventually_all_finite fin).mpr
    intro v _
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => v.clear_scalar _
  filter_upwards [h] with a ha
  intro v b c
  by_cases m : g v.val ∈ S.localLevel v.val
  · rw [S.at_odd] at m
    have hm : ∀ b c, ((S.place v).factor.proj g).val b c ∈ ringAt v := m
    exact (ringAt v).nsmul_mem (hm b c) _
  exact ha v m b c

theorem clear_both (g : (L).H) : ∃ a, S.Clears g a ∧ S.Clears g⁻¹ a :=
  ((S.clear g).and (S.clear g⁻¹)).exists

theorem move_mem {g : (L).H} {a j : OddIndex} (h : S.Clears g a) (v : OddPlace F)
    {x : Vec I (FieldAt v)} (hx : x ∈ j.domain (ringAt v)) :
    Sp.act ((S.place v).factor.proj g) x ∈ (a*j).domain (ringAt v) := by
  let M := ((S.place v).factor.proj g).val
  change (a.n*j.n) • (M *ᵥ x) ∈ Sp.Parameter.lattice (ringAt v)
  rw [mul_smul, ← mulVec_smul, ← smul_mulVec]
  intro b
  exact (ringAt v).sum_mem fun c _ => (ringAt v).mul_mem (h v b c) (hx c)

end Choices
end HamiltonSplit
end
end ACSP.Arithmetic
