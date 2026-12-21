import ACSP.OrdinaryQuadraticValues

/-! # Reducing a ternary representation to two binary equations -/
namespace ACSP.QuadraticForms
open Filter NumberField IsDedekindDomain FiniteIdeles
open scoped NumberField.AdeleRing Classical
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ι" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)

/-- The binary norm principle with one place omitted.
Positivity of a and t takes care of all real places. -/
def BinaryPrinciple (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ a b t : F, a ≠ 0 → b ≠ 0 → t ≠ 0 → Positive a → Positive t →
    ∀ q : HeightOneSpectrum (𝓞 F), (∀ v : HeightOneSpectrum (𝓞 F), v ≠ q →
      Two (algebraMap F (v.adicCompletion F) a) (algebraMap F (v.adicCompletion F) b)
        (algebraMap F (v.adicCompletion F) t)) → Two a b t

theorem ternary (pr : PrimeApproximation F) (binary : BinaryPrinciple F)
    {a b c t : F} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nt : t ≠ 0)
    (pa : Positive a) (pt : Positive t)
    (loc : ∀ v : Pl, Three ((ι v) a) ((ι v) b) ((ι v) c) ((ι v) t)) :
    Three a b c t := by
  let P := fun (v : Pl) x => Two ((ι v) a) ((ι v) b) x ∧ Two ((ι v) t) ((ι v) (-c)) x
  have scale : ∀ v x r, P v x → P v (x*r^2) :=
    fun _ _ r h => ⟨h.1.scale r,h.2.scale r⟩
  have usual : ∀ᶠ v : Pl in cofinite, True ∧ ∀ x, UnitAt v x → P v x := by
    filter_upwards [usually_two na nb,usually_two nt (neg_ne_zero.mpr nc)] with v h g
    exact ⟨trivial,fun x u => ⟨h x u,g x u⟩⟩
  have common (v : Pl) : ∃ x, x ≠ 0 ∧ P v x := by
    simp only [P,map_neg]
    exact (loc v).common ((map_ne_zero _).mpr na) ((map_ne_zero _).mpr nt)
  obtain ⟨q,_,d,nd,pd,good⟩ := patch pr P (fun _ => True) scale usual common
  exact (binary a b d na nb nd pa pd q (fun v h => (good v h).1)).join
    (binary t (-c) d nt (neg_ne_zero.mpr nc) nd pt pd q (fun v h => (good v h).2)) nd

/-- The second form is ternary. At the new prime it represents every
element, so only the binary equation has to omit a place. -/
theorem quaternary (pr : PrimeApproximation F) (binary : BinaryPrinciple F)
    {a b c e t : F} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (ne : e ≠ 0) (nt : t ≠ 0)
    (pa : Positive a) (pt : Positive t)
    (loc : ∀ v : Pl, Four ((ι v) a) ((ι v) b) ((ι v) c) ((ι v) e) ((ι v) t)) :
    Four a b c e t := by
  let T := fun (v : Pl) x => Three ((ι v) t) ((ι v) (-c)) ((ι v) (-e)) x
  let P := fun (v : Pl) x => Two ((ι v) a) ((ι v) b) x ∧ T v x
  have scale : ∀ v x r, P v x → P v (x*r^2) :=
    fun _ _ r h => ⟨h.1.scale r,h.2.scale r⟩
  have usual : ∀ᶠ v : Pl in cofinite, (∀ x, T v x) ∧ ∀ x, UnitAt v x → P v x := by
    filter_upwards [usually_two na nb,usually_three nt (neg_ne_zero.mpr nc) (neg_ne_zero.mpr ne)]
      with v h g
    exact ⟨g,fun x u => ⟨h x u,g x⟩⟩
  have common (v : Pl) : ∃ x, x ≠ 0 ∧ P v x := by
    simp only [P,T,map_neg]
    exact (loc v).common ((map_ne_zero _).mpr na) ((map_ne_zero _).mpr nt)
  obtain ⟨q,all,d,nd,pd,good⟩ := patch pr P (fun v => ∀ x, T v x) scale usual common
  refine (binary a b d na nb nd pa pd q (fun v h => (good v h).1)).join_four
    (ternary pr binary nt (neg_ne_zero.mpr nc) (neg_ne_zero.mpr ne) nd pt pd ?_) nd
  intro v
  by_cases eq : v = q
  · subst v
    exact all _
  exact (good v eq).2

end
end ACSP.QuadraticForms

