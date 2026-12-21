import ACSP.AdelicNorm
import ACSP.SplitCoordinates

/-! # Split and division coordinates of a restricted product -/
namespace ACSP.LocalGroups
open Detection NumberField IsDedekindDomain Matrix Sp Sp.Line ClassSet FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section

variable {ι P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
    {L : LocalGroups ι}

structure Place (L : LocalGroups ι) (P : Type) [Group P] [TopologicalSpace P] where
  v : ι
  chart : P ≃ₜ* L.G v

namespace Place
variable (p : Place L P)

def factor : Factor P L.H where
  incl := (L.factor p.v).incl.comp p.chart.toMulEquiv.toMonoidHom
  proj := p.chart.symm.toMulEquiv.toMonoidHom.comp (L.factor p.v).proj
  left x := by
    change p.chart.symm ((L.factor p.v).proj ((L.factor p.v).incl (p.chart x))) = x
    rw [(L.factor p.v).left,ContinuousMulEquiv.symm_apply_apply]
  apart x y h := by
    change p.chart.symm ((L.factor p.v).proj y) = 1 at h
    exact (L.factor p.v).apart _ _ ((map_eq_one_iff _ p.chart.symm.injective).mp h)

theorem inc : Continuous p.factor.incl := (L.inclusion p.v).comp p.chart.continuous
theorem pr : Continuous p.factor.proj := p.chart.symm.continuous.comp (L.projection p.v)

theorem disjoint (r : Place L Q) (ne : p.v ≠ r.v) (x : Q) :
    p.factor.proj (r.factor.incl x) = 1 := by
  change p.chart.symm ((L.factor p.v).proj ((L.factor r.v).incl (r.chart x))) = 1
  rw [L.disjoint ne,map_one]

end Place

section Split
variable {F K T D : Type} [Field F] [NumberField F] [Field K] [TopologicalSpace K]
    [Group T] [NormedDivisionRing D]
    {M : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) M}

structure Split (N : Norms (F := F) M) (K : Type) [Field K] [TopologicalSpace K]
    extends Place M (GL (Fin 2) K) where
  field : K ≃+* v.adicCompletion F
  det : ∀ g, (N.n v (chart g)).val = field g.val.det

namespace Split
variable (p : Split N K)

def determinant : LocalDeterminant N.ν p.factor where
  p := p.v
  field := p.field
  det x := by
    rw [N.at_place,← p.det]
    change _ = (N.n p.v (p.chart (p.chart.symm (x p.v)))).val
    rw [ContinuousMulEquiv.apply_symm_apply]
  support g := N.support p.v (p.chart g)

def base (r : Place M Dˣ) (ne : p.v ≠ r.v) {e : T →* M.H} {i : SL K →* T}
    (atSL : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = e (i g)) :
    SplitCoordinates N.ν e i 1 r.factor where
  v := p.factor
  norm := p.determinant
  inc := p.inc
  pr := p.pr
  vw := p.disjoint r ne
  wv := r.disjoint p.toPlace ne.symm
  atSL g := by
    have h : twist (1:Kˣ) g = g := by
      apply Subtype.ext
      change (change 1 g).val = g.val
      ext a b
      fin_cases a <;> fin_cases b <;> simp [change]
    rw [h,atSL]

end Split
end Split
end
end ACSP.LocalGroups
