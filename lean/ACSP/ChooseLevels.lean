import ACSP.CompactLevel
import ACSP.DivisionBall
import ACSP.ReplaceFactor
import ACSP.IntegralGL

/-!
# Compact open levels for the definite class set

The split and ramified places are distinct. First choose a small
compact open subgroup in the kernel of the sign. Cut it down at the
ramified place, then replace its split component by the full integral
group. Replacing this component does not affect the ramified place.
-/
namespace ACSP.ClassSet
open Matrix Sp Sp.Line Topology Detection NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing
noncomputable section

variable {F P A T D : Type} [Field F] [NumberField F] [Field P] [TopologicalSpace P]
    [Group A] [TopologicalSpace A] [Group T] [NormedDivisionRing D]
    {e : T →* A} {ν : A →* 𝔸ᶠ[F]ˣ} {ε : A → Bool} {i : SL P →* T}
    {c : Pˣ} {O : Subring P} {w : Factor Dˣ A}

structure SplitPlace (O : Subring P) (ν : A →* 𝔸ᶠ[F]ˣ) (e : T →* A)
    (i : SL P →* T) (c : Pˣ) (ε : A → Bool) (w : Factor Dˣ A) where
  p : HeightOneSpectrum (𝓞 F)
  v : Factor (GL (Fin 2) P) A
  atSL : ∀ g, v.incl (SpecialLinearGroup.toGL (twist c g)) = e (i g)
  one : ∀ t, (v.proj (e t)).val.det = 1
  support : ∀ g, Supported p (ν (v.incl g))
  ram : ∃ h, integralGL O h ∧ ε (v.incl h) = true
  inc : Continuous v.incl
  pr : Continuous v.proj
  vw : ∀ x, v.proj (w.incl x) = 1
  wv : ∀ y, w.proj (v.incl y) = 1

namespace SplitPlace
variable (L : SplitPlace O ν e i c ε w)

structure Good (U : OpenSubgroup A) : Prop where
  compact : IsCompact (U : Set A)
  integral : ∀ u ∈ U, integralGL O (L.v.proj u)
  full : ∀ g, integralGL O g → L.v.incl g ∈ U
  trivial : ∀ x ∈ U, L.v.proj x = 1 → ε x = false
  division : DivisionLevel w U.toSubgroup

variable [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [IsUltrametricDist D] [T2Space P] [IsTopologicalRing P] [CompactSpace O]
    (op : IsOpen (O : Set P)) (inc : Continuous w.incl) (pr : Continuous w.proj)
    (sign : {x | ε x = false} ∈ 𝓝 (1:A))

include op inc pr sign in
theorem choose {B : Set A} (nB : B ∈ 𝓝 (1:A)) :
    ∃ U : OpenSubgroup A, L.Good U ∧ ∀ x ∈ U, L.v.outside x ∈ B := by
  obtain ⟨E,ce,sub⟩ := compact_level (Filter.inter_mem nB sign)
  obtain ⟨V,ve,cv,div⟩ := DivisionLevel.refine w inc pr E ce
  let K := fullGL op
  let U := L.v.replaceFactor K V L.inc L.pr
  have away (x : A) (hx : x ∈ U) : L.v.outside x ∈ E :=
    ve ((L.v.mem_replace L.inc L.pr K V).mp hx).2
  refine ⟨U,⟨L.v.compact_replace L.inc L.pr K V (fullGL.compact op) cv,?_,?_,?_,
    L.v.division_replace L.inc L.pr K V w L.vw L.wv div⟩,fun x hx => (sub (away x hx)).1⟩
  · intro x hx
    exact (fullGL.mem op _).mp ((L.v.mem_replace L.inc L.pr K V).mp hx).1
  · intro g hg
    exact (L.v.incl_replace L.inc L.pr K V g).mpr ((fullGL.mem op g).mpr hg)
  · intro x hx h
    have a := away x hx
    rw [L.v.outside_eq h] at a
    exact (sub a).2

def levels (op : IsOpen (O : Set P)) (inc : Continuous w.incl) (pr : Continuous w.proj)
    (sign : {x | ε x = false} ∈ 𝓝 (1:A)) : FullSplitLevel O ν e i c ε where
  p := L.p
  v := L.v
  atSL := L.atSL
  one := L.one
  support := L.support
  ram := L.ram
  good := {U | L.Good U}
  compact _ h := h.compact
  integral _ h := h.integral
  full _ h := h.full
  trivial _ h := h.trivial
  away _ h := L.choose op inc pr sign h

end SplitPlace
end
end ACSP.ClassSet
