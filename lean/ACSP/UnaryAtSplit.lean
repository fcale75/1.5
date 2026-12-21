import ACSP.DefiniteLineLevels

/-!
# From Hecke eigenforms to the unary exclusion at a second split place

Choose the sign at the first place once. At the second place the same
level and the same Hecke basis work for all additive characters which
occur in the comparison of the two cosets.
-/
namespace ACSP.LocalGroups
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet Sp.Line FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {t : ℕ} [Fact t.Prime] (R : Points B N)
    (p : LocalGroups.Split N ℚ_[t]) {i : SL ℚ_[t] →* N.ν.ker}
    (e : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = (i g).val)
    (cp : CompactSpace (N.ν.ker ⧸ R.normOne.range))
    (hd : B.definite) (ch : Chevalley F)
local notation "T" => N.ν.ker
local notation "O" => PadicInt.subring t
local notation "k" => Coeff 2

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [ProperSpace K]
    [TotallyDisconnectedSpace K] (j : SL K →* N.ν.ker)
    (q : Balls.Local (Coeff 2) N.ν.ker K)

def Split.classicalAt (i : SL ℚ_[t] →* N.ν.ker) : Prop :=
  ∀ E : p.RamifiedSign, ∀ a : ℚ_[t]ˣ, ∀ U : OpenSubgroup L.H,
    (p.adjusted a).levelsAt O E.χ U →
      Nonempty (SplitClassical k N.ν.ker.subtype i q.i q.d.O q.m R.diagonal.range U.toSubgroup
        (normSign N.ν E.χ))

include e cp hd ch in
set_option maxHeartbeats 1200000 in
theorem Split.unary_tests (test : TestsAway F) (strong : p.strong R) (cj : Continuous q.i)
    (arith : p.classicalAt R q i) (a : Parameters (Coeff 2) t) (gt : 3 < t)
    {ι : SL ℚ_[t] →* GroupSp (Fin 3) ℚ_[t]} (ha : ActsOnPair 2 ι) :
    SplitTests R.normOne.range i q.i q.ψ
      ((WeilInput.canonical a gt).models.weil rfl _ ha).Ω := by
  let u := (UnitClasses.exists_of_base a.base Picard.padic_valuation).some
  obtain ⟨E⟩ := p.choose_sign test u
  let _ : IsLocalRing a.D.O := inferInstanceAs (IsLocalRing ℤ_[t])
  let H := fun b : a.c => E.levels R e cp hd ch u (Units.mk0 b.val (a.nz _ b.property))
  have nz : q.m ≠ 0 := by
    intro h
    exact q.nonzero (by rw [h,Nat.cast_zero])
  exact ThreeVariables.split_tests (t := q.m) (coeff := fun b : a.c => b.val) (a.three rfl) a.D
    (fun b => a.nz _ b.property) ha (integral_clopen a) a.cond.trivial (half_integral a gt)
    u.ns (p.strong_approximation e R strong) (E.sign R hd) H q.d
    (q.cl.2.mem_nhds q.d.O.zero_mem)
    (fun b U h => arith E (Units.mk0 b.val (a.nz _ b.property)) U h)
    cj q.nonzero (Nat.cast_ne_zero.mpr nz) q.lim

end
end ACSP.LocalGroups
