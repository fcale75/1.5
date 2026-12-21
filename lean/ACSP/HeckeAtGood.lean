import ACSP.GoodHeckePlaces
import ACSP.ClassicalFamily

/-!
# Hecke families at good primes of the restricted product

Use the actual double coset operators of the finite adelic group.
Their disjoint support supplies the commutation conditions. The
triviality of the sign on the level away from p supplies unramifiedness.
-/
namespace ACSP.LocalGroups.Split
open NumberField IsDedekindDomain Matrix Sp.Line ClassSet OddDivision
open scoped NumberField.AdeleRing
noncomputable section
variable {F K D T k : Type} [Field F] [NumberField F] [Field K] [TopologicalSpace K]
    [Group T] [NormedDivisionRing D] [Field k]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {e : T →* L.H} {i : SL K →* T} {Γ : Subgroup L.H} {U : OpenSubgroup L.H} {ε : L.H → Bool}
    (p : Split N K) (r : Place L Dˣ)

theorem unramified (triv : ∀ x ∈ U, p.factor.proj x = 1 → ε x = false)
    (q : N.primes U p.v r.v) (g : L.G q.val) (hg : g ∈ L.K q.val) :
    ε ((L.factor q.val).incl g) = false := by
  apply triv _ (q.property.full.incl g hg)
  change p.chart.symm ((L.factor p.v).proj ((L.factor q.val).incl g)) = 1
  rw [L.disjoint q.property.first.symm,map_one]

def family (atSL : ∀ g, p.factor.incl (SpecialLinearGroup.toGL g) = e (i g))
    (triv : ∀ x ∈ U, p.factor.proj x = 1 → ε x = false) (cp : IsCompact (U : Set L.H))
    (spec : ClassicalSpectrum k r.factor.incl (N.ν.comp r.factor.incl) (principalUnits D)
      Γ U.toSubgroup ε (Norms.operator (N := N) (p := p.v) (r := r.v) cp)) :
    ClassicalFamily k e i r.factor.incl (N.ν.comp r.factor.incl)
      (principalUnits D) Γ U.toSubgroup ε where
  Q := N.primes U p.v r.v
  place := Norms.operator cp
  first q g := by
    rw [← atSL]
    exact L.disjoint q.property.first (p.chart (SpecialLinearGroup.toGL g))
  second q h := L.disjoint q.property.second (r.chart h)
  unram q u hu := p.unramified r triv q _ (q.property.full.proj u hu)
  spectrum := spec

end
end ACSP.LocalGroups.Split
