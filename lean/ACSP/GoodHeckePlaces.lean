import ACSP.StandardPlace

/-! # Good finite primes and the Hecke operators they define -/
namespace ACSP.LocalGroups.Norms
open Filter NumberField IsDedekindDomain HeightOneSpectrum Matrix FiniteIdeles ClassSet
open scoped NumberField.AdeleRing
noncomputable section

variable {F : Type} [Field F] [NumberField F] {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    (N : Norms (F := F) L)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

def StandardAlmostEverywhere : Prop :=
  ∀ᶠ q in cofinite, Nonempty (Standard L q (N.n q))

structure Good (U : OpenSubgroup L.H) (p r q : Pl) : Prop where
  split : Nonempty (Standard L q (N.n q))
  odd : val q ((data F).δ (Units.mk0 (2:F) two_ne_zero)) = 1
  first : q ≠ p
  second : q ≠ r
  full : L.Full U q

def primes (U : OpenSubgroup L.H) (p r : Pl) := {q | N.Good U p r q}

variable {N} {U : OpenSubgroup L.H} {p r : HeightOneSpectrum (𝓞 F)}

theorem good_cofinite (ord : N.StandardAlmostEverywhere) (cp : IsCompact (U : Set L.H))
    (p r : Pl) : N.primes U p r ∈ cofinite := by
  filter_upwards [ord,FiniteIdeles.support ((data F).δ (Units.mk0 (2:F) two_ne_zero)),
    (Set.finite_singleton p).compl_mem_cofinite,(Set.finite_singleton r).compl_mem_cofinite,
    L.full U cp] with q h o ne ne' full
  exact ⟨h,o,ne,ne',full⟩

def operator (cp : IsCompact (U : Set L.H)) (q : N.primes U p r) :
    HeckePlace U.toSubgroup := q.property.full.hecke cp q.property.split.some.direction

theorem norm_operator (cp : IsCompact (U : Set L.H)) (q : N.primes U p r) :
    Valued.v ((N.ν (operator cp q).element).val q.val) = WithZero.exp (-1 : ℤ) := by
  rw [← component_val,N.at_place]
  let a := q.property.split.some.direction
  change Valued.v (N.n q.val ((L.factor q.val).proj ((L.factor q.val).incl a))).val = _
  rw [(L.factor q.val).left]
  exact q.property.split.some.valuation

theorem away_operator (cp : IsCompact (U : Set L.H)) (q : N.primes U p r) :
    Supported q.val (N.ν (operator cp q).element) :=
  N.support _ _

end
end ACSP.LocalGroups.Norms
