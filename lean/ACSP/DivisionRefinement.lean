import ACSP.DivisionClassForms
import ACSP.DivisionBall
import ACSP.HeckeSubspace

/-! # Refining the level without changing the operators at the other primes -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset Weil
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)} {R : Reciprocity F}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {K : Type} [Field K] [CharZero K]
local notation "Y" => Classes Γ V.toSubgroup → K
local notation "K₂" => PadicAlgCl 2
local notation "S" => principalUnits D
local notation "ν" => r.localNorm N
local notation "Pl" => HeightOneSpectrum (𝓞 F)


/-- Keep the intersection with the kernel of the projection at r unchanged. -/
structure OnlyAt (r : L.Place Dˣ) (V U : OpenSubgroup L.H) : Prop where
  le : V ≤ U
  away : ∀ x ∈ U, r.factor.proj x = 1 → x ∈ V

omit [NumberField F] in
theorem Place.refine_division [IsUltrametricDist D] (r : L.Place Dˣ)
    (cp : IsCompact (U : Set L.H)) :
    ∃ V : OpenSubgroup L.H, OnlyAt r V U ∧ IsCompact (V : Set L.H) ∧
      DivisionLevel r.factor V.toSubgroup := by
  obtain ⟨E,le,_,h⟩ := DivisionLevel.refine r.factor r.inc r.pr U cp
  let V := U ⊓ OpenSubgroup.comap r.factor.proj r.pr (OpenSubgroup.comap r.factor.incl r.inc E)
  have sub : V ≤ U := inf_le_left
  have incl (x : Dˣ) : r.factor.incl x ∈ V ↔ r.factor.incl x ∈ E := by
    unfold V
    rw [OpenSubgroup.mem_inf,OpenSubgroup.mem_comap,OpenSubgroup.mem_comap,r.factor.left]
    exact ⟨And.right,fun a => ⟨le a,a⟩⟩
  refine ⟨V,⟨sub,?_⟩,cp.of_isClosed_subset V.isClosed sub,⟨?_,?_⟩⟩
  · intro x hx pr
    refine ⟨hx,?_⟩
    change r.factor.incl (r.factor.proj x) ∈ E
    rw [pr,map_one]
    exact E.one_mem
  · exact fun x hx => (incl _).mpr hx.2
  obtain ⟨b,ball⟩ := h.ball
  exact ⟨b,fun x => (incl x).trans (ball x)⟩

namespace OnlyAt
variable (h : OnlyAt r V U)

omit [NumberField F] in
theorem full {w : Pl} (a : L.Full U w) (ne : w ≠ r.v) (h : OnlyAt r V U) :
    L.Full V w := by
  refine ⟨fun x hx => a.proj x (h.le hx),fun g hg => h.away _ (a.incl _ hg) ?_⟩
  change r.chart.symm ((L.factor r.v).proj ((L.factor w).incl g)) = 1
  rw [L.disjoint ne.symm,map_one]

def good (q : N.primes U p r.v) : N.primes V p r.v :=
  ⟨q.val,q.property.split,q.property.odd,q.property.first,q.property.second,
    h.full q.property.full q.property.second⟩

end OnlyAt

end
end ACSP.LocalGroups
