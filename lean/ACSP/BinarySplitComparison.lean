import ACSP.OddTraceCuspidal
import ACSP.BinaryClassIdentity

/-! # Replacing the arithmetic comparison by a parity identity at one level -/
namespace ACSP.LocalGroups
open NumberField IsDedekindDomain Matrix ClassSet OddDivision FiniteIdeles Hecke
open Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F D : Type} [Field F] [NumberField F] [NormedDivisionRing D]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {R : Reciprocity F} {Γ : Subgroup L.H} {U : OpenSubgroup L.H}
    {t : ℕ} [Fact t.Prime] {s : Split N ℚ_[t]} {r : L.Place Dˣ}

open ClassSet.OddShift

def Split.BinaryAt (s : Split N ℚ_[t]) (R : Reciprocity F) (Γ : Subgroup L.H)
    (r : L.Place Dˣ) (U : OpenSubgroup L.H) : Prop :=
  Finite (Classes Γ U.toSubgroup) → DivisionLevel r.factor U.toSubgroup →
  ∀ (d : Dˣ), d ∈ principalUnits D → N.ν (r.factor.incl d) = 1 →
  ∀ χ : 𝔸ᶠ[F]ˣ →* C2, Nonempty (Associated R χ) →
    (∀ γ ∈ Γ, normSign N.ν χ γ = false) →
    (∀ x ∈ U, s.factor.proj x = 1 → normSign N.ν χ x = false) →
    (∃ z, Supported s.v z ∧ z ∈ (integral F).units ∧ bit (χ z) = true) →
    ∃ S : Finset L.H,
      (∀ y ∈ S, normSign N.ν χ y = true ∧ Commute y (r.factor.incl d) ∧
        ∀ g : Sp.Line.SL ℚ_[t], Commute y (s.factor.incl (SpecialLinearGroup.toGL g))) ∧
      Binary Γ U.toSubgroup (r.factor.incl d) S

theorem Split.BinaryAt.comparison [IsUltrametricDist D] (h : s.BinaryAt R Γ r U) :
    s.ComparisonAt R Γ r U := by
  intro T grp e i u d χ C atSL trivial sgn apart _ ram l _ odd _ decay fin div eq hd norm
  obtain ⟨g,hg,flag⟩ := ram
  have im : C.η g ∈ χ '' {z | Supported s.v z ∧ z ∈ (integral F).units} := by
    rw [← C.units]
    exact ⟨g,hg,rfl⟩
  obtain ⟨z,⟨sup,unit⟩,hz⟩ := im
  obtain ⟨S,supp,act⟩ := h fin div d hd (eq.symm ▸ norm) χ ⟨C⟩ sgn.rational trivial
    ⟨z,sup,unit,hz.symm ▸ flag⟩
  obtain ⟨n,period,hn⟩ := principal_period (U := U.toSubgroup) odd decay hd r.inc U.isOpen
  have ha := div.normalizes d
  rw [eq] at ha hn act
  apply (opposite_iff sgn apart ha period hn).mp
  refine ⟨S,?_,(binary_iff _ ha).mp act⟩
  intro y hy
  obtain ⟨neg,comm,sl⟩ := supp y hy
  rw [eq] at comm
  exact ⟨comm.eq,fun g => by rw [← atSL]; exact (sl g).eq,neg⟩

theorem Split.ComparisonAt.binary (h : s.ComparisonAt R Γ r U)
    (ord : N.StandardAlmostEverywhere) (cp : IsCompact (U : Set L.H)) (ne : r.v ≠ s.v)
    {l : ℕ} (prime : l.Prime) (odd : Odd l) (over : (l : 𝓞 F) ∈ r.v.asIdeal)
    (decay : ‖(l : D)‖ < 1) : s.BinaryAt R Γ r U := by
  rintro fin div d hd norm χ ⟨C⟩ rat trivial ⟨z,sup,unit,flag⟩
  let u : N.ν.ker := ⟨r.factor.incl d,norm⟩
  let j := s.chart.toMulEquiv.toMonoidHom.comp SpecialLinearGroup.toGL
  have normSL (g : Sp.Line.SL ℚ_[t]) : N.n s.v (j g) = 1 := by
    apply Units.ext
    exact (s.det (SpecialLinearGroup.toGL g)).trans
      ((congrArg s.field g.property).trans (map_one _))
  let i := N.single j normSL
  have apart (g) : u*i g = i g*u := Subtype.ext
    (r.factor.apart d _ (r.disjoint s.toPlace ne (SpecialLinearGroup.toGL g)))
  have sgn : Sign N.ν.ker.subtype Γ (normSign N.ν χ) := by
    refine ⟨fun x y => ?_,rat,fun x => ?_⟩
    · rw [normSign,map_mul,map_mul,bit_mul]; rfl
    rw [normSign,Subgroup.subtype_apply,MonoidHom.mem_ker.mp x.property,map_one]
    decide
  have ar := h N.ν.ker.subtype i u d χ C (fun _ => rfl) trivial sgn apart
    (Norms.good_cofinite ord cp _ _) (C.ramified _ sup unit flag)
    prime odd over decay fin div rfl hd norm
  have ha : N.ν.ker.subtype u ∈ Subgroup.normalizer (U.toSubgroup : Set L.H) := div.normalizes d
  obtain ⟨S,allowed,act⟩ := Opposite.of_arithmetic ar sgn apart ha
  exact ⟨S,fun y hy => ⟨(allowed y hy).sign,(allowed y hy).unit,(allowed y hy).split⟩,
    (binary_iff (Coeff 2) ha).mpr act⟩

end
end ACSP.LocalGroups
