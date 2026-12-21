import ACSP.OneAxisInversion
import ACSP.TwoAxisGeneration

/-! # Centrality from the two vector orbits at one level -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel Topology NumberField IsDedekindDomain OddDivision Sp
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation
noncomputable section
variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel F D)
    (d : I → Fˣ) (norm : B.NormTheorem)
local notation "Pl" => HeightOneSpectrum (𝓞 F)


open Kernel Detection

def BothOrbitsAway (i j : I) (v : Pl) : Prop :=
  let L := groups B d
  letI := (L.factor v).normal
  let H := (L.factor v).incl.range
  ∃ U : OpenSubgroup L.H, IsCompact (U : Set L.H) ∧
    ∀ l, l = i ∨ l = j → OpenOrbit ((QuotientGroup.mk' H).comp (diagonal B d))
      (awayLevel U H) (B.vectorFixer d l)

variable [CharZero D] {σ : F →+* ℝ} {i j' : I}

include norm in
theorem axis_central (hd : B.definite)
    (neg : σ (d i).val < 0) (pos : 0 < σ (d j').val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ l, 0 < ν (d l).val)
    (v : Pl) (orb : BothOrbitsAway B d i j' v) :
    CentralAway (diagonal B d) v := by
  let L := groups B d
  have := (L.factor v).normal
  have := factor_closed (L.factor v) (L.inclusion v) (L.projection v)
  obtain ⟨U,cp,h⟩ := orb
  let H := (L.factor v).incl.range
  have := away_disconnected U H cp
  let q := QuotientGroup.mk' H
  let ρ := q.comp (diagonal B d)
  let V := awayLevel U H
  have cq : Continuous q := QuotientGroup.continuous_mk
  have cv : IsCompact (V : Set (L.H ⧸ H)) := cp.image cq
  let Z := Subgroup.centralizer ((p ρ V).ker : Set (GroupOf ρ V))
  have eq : Z.comap (j ρ V) = ⊤ := B.two_axes_normal_generation d hd norm neg pos other _
    (fun l hl t fix => OpenOrbit.commutes ρ V _ cv (h l hl) t fix)
  have all (a : GroupOf ρ V) : a ∈ Z := by
    refine (rational_dense ρ (cosetAction ρ V)).induction_on a
      (show IsClosed (Z : Set (GroupOf ρ V)) from Set.isClosed_centralizer _) ?_
    intro r
    change r ∈ Z.comap (j ρ V)
    rw [eq]
    trivial
  refine ⟨U,cp,?_⟩
  intro x hx
  exact Subgroup.mem_center_iff.mpr fun a => (Subgroup.mem_centralizer_iff.mp (all a) x hx).symm

end
end ACSP.Arithmetic.FiniteIsometries
