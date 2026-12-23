import ACSP.AwayProductLevel
import ACSP.OddTowerCorollary

/-! # The tower of arithmetic groups for a prescribed compact open away from v -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter HamiltonSplit Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
open Kernel OddDivision
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
open Sp.Parameter.Depth
variable {d : Fin 3 ⊕ I → Fˣ} {v : OddPlace F}

/-- Conjugation by a rational similitude with multiplier of odd valuation
preserves the condition away from v on rational points. -/
def oddSimilitude (v : OddPlace F)
    (U : OpenSubgroup ((groups B d).factor v.val).proj.ker) : Prop :=
  ∃ (s : Fˣ) (t : ℤ) (T : ((Fin 3 ⊕ I) → D) ≃ₗ[D] ((Fin 3 ⊕ I) → D))
    (sim : ∀ x y, (B.hermitian d).h (T x) (T y) = s.val • (B.hermitian d).h x y),
    Valued.v (algebraMap F (FieldAt v) s.val) = WithZero.exp (-t) ∧ t % 2 = 1 ∧
    ∀ x, ((groups B d).factor v.val).away
      (diagonal B d ((B.hermitian d).similarityAction T sim x)) ∈ U ↔
        ((groups B d).factor v.val).away (diagonal B d x) ∈ U

set_option maxHeartbeats 85000

theorem away_extension {ι : Type} (M : LocalGroups ι) (w : ι)
    (U : OpenSubgroup (M.factor w).proj.ker) (cu : IsCompact (U : Set (M.factor w).proj.ker)) :
    ∃ V : OpenSubgroup M.H, IsCompact (V : Set M.H) ∧
      ∀ x, (M.factor w).outside x ∈ V ↔ (M.factor w).away x ∈ U :=
  ⟨(M.factor w).productLevel (M.K w) U (M.inclusion w) (M.projection w),
    (M.factor w).product_compact (M.inclusion w) (M.projection w) _ _
      (isCompact_iff_compactSpace.mpr (M.compact w)) cu,
    (M.factor w).product_outside (M.inclusion w) (M.projection w) _ _⟩

def awayCounts (d : Fin 3 ⊕ I → Fˣ) (v : OddPlace F) (c : Integral B v.val) : Prop :=
  ∀ (U : OpenSubgroup ((groups B d).factor v.val).proj.ker),
    IsCompact (U : Set ((groups B d).factor v.val).proj.ker) →
    ∀ π : (FieldAt v)ˣ, Valued.v π.val = WithZero.exp (-1 : ℤ) →
    ∃ Γ : ℕ → Subgroup (B.hermitian d).group,
      (∀ j x, x ∈ Γ j ↔ ((groups B d).factor v.val).away (diagonal B d x) ∈ U ∧
        Principal (ringAt v) (π.val^j) ((splitRows c).splitMap d x)) ∧
      (∀ j, FiniteDimensional (Coeff 2) (Cohom (Γ j) (Coeff 2))) ∧
      ThreeConstants (Ideal.absNorm v.val.asIdeal ^ Fintype.card (Fin 3 ⊕ I))
        (fun j => Module.finrank (Coeff 2) (Cohom (Γ j) (Coeff 2)))
        (oddSimilitude (B := B) (d := d) v U)

theorem abstract_counts {S G : Type} [Group S] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {δ : S →* G} {U : OpenSubgroup G} (v : OddPlace F)
    (T : Tower δ U I (ringAt v)) (gen : Generated δ)
    (π : (FieldAt v)ˣ) (unif : Valued.v π.val = WithZero.exp (-1 : ℤ))
    (P : S → Prop) (f : S → GroupSp I (FieldAt v))
    (cond : ∀ x, δ x ∈ T.B ↔ P x) (proj : ∀ x, T.place.proj (δ x) = f x)
    (Q : ℕ) (N : Prop) (h : ThreeConstants Q (hOne v.val unif T (Coeff 2)) N) :
    ∃ Γ : ℕ → Subgroup S,
      (∀ j x, x ∈ Γ j ↔ P x ∧ Principal (ringAt v) (π.val^j) (f x)) ∧
      (∀ j, FiniteDimensional (Coeff 2) (Cohom (Γ j) (Coeff 2))) ∧
      ThreeConstants Q (fun j => Module.finrank (Coeff 2) (Cohom (Γ j) (Coeff 2))) N := by
  have := Generated.fg δ U T.compact gen
  have mem : π.val ∈ ringAt v := generator_mem v.val unif
  refine ⟨T.gamma (π := π) mem,?_,fun j => T.finite (k := Coeff 2) (π := π) mem j,h⟩
  intro j x
  rw [T.member,cond,proj]

theorem normal_at_away (V : OpenSubgroup (groups B d).H)
    (U : OpenSubgroup ((groups B d).factor v.val).proj.ker)
    (away : ∀ x, ((groups B d).factor v.val).outside x ∈ V ↔
      ((groups B d).factor v.val).away x ∈ U) :
    oddSimilitude (B := B) (d := d) v U → normalizesAway (B := B) (d := d) v V := by
  rintro ⟨s,t,f,sim,val,odd,h⟩
  exact ⟨s,t,f,sim,val,odd,fun x => (away _).trans ((h x).trans (away _).symm)⟩

theorem chart_condition {ι S P : Type} [Group S] [NontriviallyNormedField P]
    [ProperSpace P] {M : LocalGroups ι} {δ : S →* M.H}
    {O : Subring P} (z : M.Place (GroupSp I P)) (int : Sp.Parameter.Integral O)
    (V : OpenSubgroup M.H) (cp : IsCompact (V : Set M.H))
    (dense : DenseRange δ) (x : M.H) :
    x ∈ (Sp.Parameter.Depth.atPlace z.factor z.inc z.pr int V cp dense).B ↔
    (M.factor z.v).outside x ∈ V := by
  change z.factor.outside x ∈ V ↔ _
  rw [omit_chart]

theorem away_membership (dense : DenseRange (diagonal B d)) (c : Integral B v.val)
    (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H))
    (x : (B.hermitian d).group) :
    diagonal B d x ∈ (hamiltonOddTower (B := B) (d := d) (v := v) dense c V cp).B ↔
    ((groups B d).factor v.val).outside (diagonal B d x) ∈ V := by
    let _ : CompactSpace (ringAt v) := FiniteIdeles.local_compact v.val
    let int : Sp.Parameter.Integral (ringAt v) :=
      Balls.Local.integral (v.val.adicCompletionIntegers F).mem_or_inv_mem
    exact chart_condition (splitFactor c d) int V cp dense (diagonal B d x)

theorem away_projection (dense : DenseRange (diagonal B d)) (c : Integral B v.val)
    (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H))
    (x : (B.hermitian d).group) :
    (hamiltonOddTower (B := B) (d := d) (v := v) dense c V cp).place.proj (diagonal B d x) =
    (splitRows c).splitMap d x := split_rational c d x

theorem change_condition {Q : ℕ} {h : ℕ → ℕ} {N M : Prop}
    (f : M → N) (hg : ThreeConstants Q h N) : ThreeConstants Q h M := by
  obtain ⟨a,b,eq,r⟩ := hg
  exact ⟨a,b,eq,fun x => r (f x)⟩

theorem counts_at_away (gen : Generated (diagonal B d)) (dense : DenseRange (diagonal B d))
    (c : Integral B v.val)
    (counts : ∀ (V : OpenSubgroup (groups B d).H) (cp : IsCompact (V : Set (groups B d).H))
        (π : (FieldAt v)ˣ) (unif : Valued.v π.val = WithZero.exp (-1 : ℤ)),
        ThreeConstants (Ideal.absNorm v.val.asIdeal ^ Fintype.card (Fin 3 ⊕ I))
          (hOne v.val unif (hamiltonOddTower (B := B) (d := d) (v := v) dense c V cp) (Coeff 2))
          (normalizesAway (B := B) (d := d) v V)) : awayCounts d v c := by
  intro U cu π unif
  obtain ⟨V,cp,away⟩ := away_extension (groups B d) v.val U cu
  let T := hamiltonOddTower (B := B) (d := d) (v := v) dense c V cp
  refine abstract_counts v T gen π unif
    (fun x => ((groups B d).factor v.val).away (diagonal B d x) ∈ U)
    ((splitRows c).splitMap d)
    (fun x => (away_membership (v := v) dense c V cp x).trans (away _))
    (away_projection (v := v) dense c V cp) _ _ ?_
  exact change_condition (normal_at_away (v := v) V U away) (counts V cp π unif)

end
end ACSP.Arithmetic.FiniteIsometries
