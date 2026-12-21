import ACSP.AutomorphicForms
import ACSP.SphericalLevel
import ACSP.StrongAway
import ACSP.ClassicalAtSplit

/-!
# Using the same trace comparison when the second place is split
-/
namespace ACSP.LocalGroups.Split
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet Sp.Line FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {t : ℕ} [Fact t.Prime] {R : Points B N}
    {p : LocalGroups.Split N ℚ_[t]}

theorem strong_of_away (approx : Arithmetic.StrongAway (R.diagonal.comp Unitary.toUnits)
    (fun v => (N.n v).ker) p.v) : p.strong R := by
  intro g hg one
  refine approx.closure p.toPlace g ?_ one
  intro v
  rw [MonoidHom.mem_ker,← N.at_place,MonoidHom.mem_ker.mp hg,map_one]

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [ProperSpace K]
    [TotallyDisconnectedSpace K] {q : Balls.Local (Coeff 2) N.ν.ker K}
    {r : LocalGroups.Split N K} {C : Reciprocity F}

set_option maxHeartbeats 750000 in
theorem formsAt_of_standard (ne : r.v ≠ p.v)
    (forms : p.StandardForms C R.diagonal.range r.toPlace
      GeneralLinearGroup.det (principalGL q.d.O q.m)) : p.formsAt R q r C := by
  intro c U cp full
  obtain ⟨V,a,cv,mem,h,away⟩ := p.standard_level (SplitCoordinates.dilation c) U cp full
  obtain ⟨E⟩ := forms V cv mem
  obtain ⟨J,b,B,hb⟩ := E.basis
  refine ⟨{
    K := PadicAlgCl 2
    decay := by simpa only [Nat.cast_ofNat] using Hecke.padic_small 2
    σ := (Hecke.padic_reduction 2).choose
    surj := (Hecke.padic_reduction 2).choose_spec
    I := J
    B := B.map (h.move R.diagonal.range (PadicAlgCl 2))
    ρ := E.lift ∘ b
    cont := fun l => (E.integral (b l)).cont
    unram := fun l => E.unram_lift (b l)
    eigen := ?_
    depth := ?_ }⟩
  · intro l u
    rw [Module.Basis.map_apply,hb,h.hecke_move _ _ (same_operator h away cp cv u),
      E.eigen_lift,map_smul]
    rfl
  intro l n sc
  have comm (g : GL (Fin 2) K) : Commute a (r.factor.incl g) :=
    ((L.factor r.v).apart (r.chart g) a (away _ ne)).symm
  rw [Module.Basis.map_apply,hb]
  have e : h.move R.diagonal.range (PadicAlgCl 2) (E.f (b l)) ∘ DoubleCoset.mk R.diagonal.range U.toSubgroup =
      right (PadicAlgCl 2) a (E.f (b l) ∘ DoubleCoset.mk R.diagonal.range V.toSubgroup) :=
    funext (h.move_mk (E.f (b l)))
  rw [e]
  exact depth_translate comm (E.depth (b l) n sc)

end
end ACSP.LocalGroups.Split
