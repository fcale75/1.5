import ACSP.ExceptionalCompletion
import ACSP.EmbeddingUnits

/-! # Evaluating a product of local characters at a principal element -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "ι" => algebraMap (𝓞 E) E
open PrimeGenerator
variable {k : Type} [Field k]


namespace LocalProduct

def embed (q : Pl) : Eˣ →* (q.adicCompletion E)ˣ :=
  Units.map (algebraMap E (q.adicCompletion E)).toMonoidHom

def includeUnits (q : Pl) : (q.adicCompletionIntegers E)ˣ →* (q.adicCompletion E)ˣ :=
  Units.map (q.adicCompletionIntegers E).subtype.toMonoidHom

theorem continuous_include (q : Pl) : Continuous (includeUnits q) :=
  Units.continuous_map continuous_subtype_val

theorem unit_value (q : Pl) (x : Eˣ) (hx : q.valuationOfNeZero x = 1) :
    ∃ u, includeUnits q u = embed q x := by
  have hv : Valued.v (algebraMap E (q.adicCompletion E) x.val) = 1 := by
    rw [algebraMap_adicCompletion]
    refine (adicCompletion.valued_coe E q x.val).trans ?_
    rw [← valuationOfNeZero_eq,hx,WithZero.coe_one]
  let a : q.adicCompletionIntegers E := ⟨_,hv.le⟩
  have h : IsUnit a := adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hv
  exact ⟨h.unit,Units.ext rfl⟩

theorem four {X : Type} {a b c d : X} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (S : Finset X) (sa : a ∉ S) (sb : b ∉ S) (sc : c ∉ S) (sd : d ∉ S)
    (f : X → kˣ) (unram : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → x ∉ S → f x = 1)
    (product : ∏ᶠ x, f x = 1) :
    f a * f b * f c * f d * ∏ i : S, f i.val = 1 := by
  classical
  have sub : Function.mulSupport f ⊆ (↑(insert a (insert b (insert c (insert d S)))) : Set X) := by
    intro x hx
    by_contra h
    simp only [Finset.mem_coe,Finset.mem_insert,not_or] at h
    exact hx (unram x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  rw [finprod_eq_prod_of_mulSupport_subset f sub,
    Finset.prod_insert (by simp [ab,ac,ad,sa]),Finset.prod_insert (by simp [bc,bd,sb]),
    Finset.prod_insert (by simp [cd,sc]),Finset.prod_insert sd,← S.prod_attach f] at product
  simpa only [mul_assoc,Finset.univ_eq_attach] using product

end LocalProduct
end
end ACSP.TwoLines
